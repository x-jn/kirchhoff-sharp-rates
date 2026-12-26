module

public import Kirchhoff.Sharp.NecessaryClock
public import Mathlib.Analysis.PSeries

@[expose] public section

/-!
# A monotone cost determined by the actual initial spectrum

Every nonzero high mode is charged at its logarithmic energy loss.
Zero modes are omitted from the cost. A finite support would contradict
unboundedness of the mass, so every tail contains a charged mode.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary MeasureTheory
open scoped Topology

variable {X : Flow} {T x r : ℝ} {a : ℕ → ℝ} {n : ℕ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

/-- Initial doubled energy of one linear mode. -/
def inputEnergy (f g : ℝ → ℝ) (n : ℕ) : ℝ :=
  freq n ^ 2 * coeff f n ^ 2 + coeff g n ^ 2

theorem inputEnergy_modal (hu : SmoothSolution u T u₀ u₁) (n : ℕ) :
    inputEnergy u₀ u₁ n = (Flow.physical T u).e n 0 := by
  have hq : coeff (u 0) n = coeff u₀ n :=
    setIntegral_congr_fun measurableSet_Ioo fun x hx =>
      congrArg (fun z => z * sine n x) (hu.initial x (Ioo_subset_Icc_self hx)).1
  have hp : coeff (velocity u 0) n = coeff u₁ n :=
    setIntegral_congr_fun measurableSet_Ioo fun x hx =>
      congrArg (fun z => z * sine n x) (hu.initial x (Ioo_subset_Icc_self hx)).2
  simp only [inputEnergy,Flow.e,Flow.physical,hq,hp,add_comm (coeff u₁ _ ^ 2)]

/-- A mode of positive initial energy occurs beyond every cutoff. -/
def UnboundedSupport (a : ℕ → ℝ) : Prop :=
  ∀ N : ℝ, ∃ n, N ≤ freq n ∧ 0 < a n

theorem unbounded_support (h : X.Valid T) (hb : X.Unbounded T) :
    UnboundedSupport (fun n => X.e n 0) := by
  intro N
  by_contra! hfin
  obtain ⟨t,ht,hlarge⟩ := hb √(X.E*N^2)
  apply hlarge.not_ge
  apply Real.sqrt_le_sqrt
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (sub_le_self X.E (by positivity : 0 ≤ (X.c t - 1)^2 / 2)) (sq_nonneg N))
  have he := (h.energy t ht).mul_right (N^2)
  rw [← he.tsum_eq, ← (h.mass t ht).tsum_eq]
  refine (h.mass t ht).summable.tsum_le_tsum (fun n => ?_) he.summable
  rcases le_total (freq n) N with hn|hn
  · rw [mul_comm _ (X.e n t)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (freq_pos n).le hn 2) (X.e_nonneg ..)
  · have hz := le_antisymm (hfin n hn) (X.e_nonneg ..)
    have hm := h.coarse_bound n ht
    rw [hz,mul_zero,zero_mul] at hm
    rw [le_antisymm hm (X.e_nonneg ..),mul_zero,zero_mul]

theorem input_support (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hb : unbounded T u) : UnboundedSupport (inputEnergy u₀ u₁) := by
  simpa only [← inputEnergy_modal hu] using unbounded_support (valid hu hT) hb

def supportCost (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ n, x ≤ freq n ∧ 0 < a n ∧
    v = freq n * max 1 (-log (a n))}

theorem UnboundedSupport.nonempty (ha : UnboundedSupport a) (x : ℝ) :
    {v : ℝ | ∃ n, x ≤ freq n ∧ 0 < a n ∧
      v = freq n * max 1 (-log (a n))}.Nonempty := by
  obtain ⟨n,hn,hp⟩ := ha x
  exact ⟨_,n,hn,hp,rfl⟩

private theorem support_lower (a : ℕ → ℝ) (x : ℝ) :
    x ∈ lowerBounds {v : ℝ | ∃ n, x ≤ freq n ∧ 0 < a n ∧
      v = freq n * max 1 (-log (a n))} := by
  rintro _ ⟨n,hn,_,rfl⟩
  exact hn.trans (le_mul_of_one_le_right (freq_pos n).le (le_max_left ..))

theorem supportCost_le (hn : x ≤ freq n) (hp : 0 < a n) :
    supportCost a x ≤ freq n * max 1 (-log (a n)) :=
  csInf_le ⟨x,support_lower a x⟩ ⟨n,hn,hp,rfl⟩

theorem UnboundedSupport.le_cost (ha : UnboundedSupport a) (x : ℝ) :
    x ≤ supportCost a x :=
  le_csInf (ha.nonempty x) (support_lower a x)

theorem UnboundedSupport.mono (ha : UnboundedSupport a) : Monotone (supportCost a) := by
  intro x y hxy
  apply le_csInf (ha.nonempty y)
  rintro _ ⟨n,hn,hp,rfl⟩
  exact supportCost_le (hxy.trans hn) hp

theorem UnboundedSupport.tendsto (ha : UnboundedSupport a) :
    Tendsto (supportCost a) atTop atTop :=
  tendsto_atTop_mono ha.le_cost tendsto_id

theorem UnboundedSupport.exists_lt (ha : UnboundedSupport a) {C : ℝ}
    (hC : supportCost a x < C) :
    ∃ n, x ≤ freq n ∧ 0 < a n ∧ freq n * max 1 (-log (a n)) < C := by
  obtain ⟨_,⟨n,hn,hp,rfl⟩,hc⟩ := exists_lt_of_csInf_lt (ha.nonempty x) hC
  exact ⟨n,hn,hp,hc⟩

/-- The spectral cost divided by the frequency is an admissible weight
at every radius strictly below one half. -/
def supportWeight (a : ℕ → ℝ) (x : ℝ) := supportCost a x / x

theorem UnboundedSupport.comparison (ha : UnboundedSupport a) :
    ∀ᶠ N in atTop, ∀ n, N ≤ freq n → supportCost a N ≤ freq n * supportWeight a (freq n) := by
  refine Eventually.of_forall fun N n hn => ?_
  rw [supportWeight,mul_div_cancel₀ _ (freq_pos n).ne']
  exact ha.mono hn

#print axioms unbounded_support
#print axioms input_support
#print axioms UnboundedSupport.exists_lt

end Kirchhoff.Sharp
