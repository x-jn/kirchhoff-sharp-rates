module

public import Kirchhoff.Sharp.NecessaryVirialModes
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

/-!
# Terminal energy below any fixed multiple of reciprocal time

For fixed K, the terminal coordinates dominate all modes of frequency
at most K/h throughout the interval [T-h,T). Their two partial energies
therefore converge uniformly to the terminal sums. This argument only
uses the finite energy and the fixed-mode comparison.
-/

noncomputable section
namespace Kirchhoff.Sharp.Virial

open Real Set Filter Necessary
open scoped Topology

variable {T K : ℝ} {p q : ℕ → ℝ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

/-- Pairs of interval lengths and observation times in [T-h,T). -/
def terminalStrip (T : ℝ) : Filter (ℝ × ℝ) :=
  (𝓝[>] (0:ℝ) ×ˢ 𝓝[<] T) ⊓ 𝓟 {w | T-w.1 ≤ w.2}

theorem strip_fst : Tendsto Prod.fst (terminalStrip T) (𝓝 0) :=
  (show Tendsto Prod.fst (terminalStrip T) (𝓝[>] 0) from
    tendsto_fst.mono_left inf_le_left).mono_right nhdsWithin_le_nhds

theorem strip_snd : Tendsto Prod.snd (terminalStrip T) (𝓝[<] T) :=
  tendsto_snd.mono_left inf_le_left

theorem strip_inside : ∀ᶠ w in terminalStrip T, T-w.1 ≤ w.2 := by
  rw [terminalStrip,eventually_inf_principal]
  exact Eventually.of_forall fun _ h => h

theorem strip_uniform {P : ℝ × ℝ → Prop} (he : ∀ᶠ w in terminalStrip T, P w) :
    ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ s ∈ Ico (T-y) T, P (y,s) := by
  rw [terminalStrip,eventually_inf_principal] at he
  obtain ⟨A,hA,B,hB,hsub⟩ := Filter.mem_prod_iff.mp he
  obtain ⟨a,ha,hs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hB
  filter_upwards [hA,Ioo_mem_nhdsGT (sub_pos.mpr ha)] with y hy hy' s hs'
  have hmem : s ∈ B := hs ⟨by linarith only [hy'.2,hs'.1],hs'.2⟩
  exact hsub (show (y,s) ∈ A ×ˢ B from ⟨hy,hmem⟩) hs'.1

def lowSum (K y : ℝ) (a : ℕ → ℝ) := ∑' n, (1-high K y n) * a n

theorem low_limit (h : TracePair T u p q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (hK : 0 < K)
    {f : ℝ → ℕ → ℝ} {g : ℕ → ℝ}
    (hf : ∀ n, Tendsto (fun t => f t n) (𝓝[<] T) (𝓝 (g n)))
    (hb : ∀ t ∈ Ico 0 T, ∀ n, ‖f t n‖ ≤ (Flow.physical T u).e n t) :
    Tendsto (fun w => lowSum K w.1 (f w.2)) (terminalStrip T) (𝓝 (∑' n, g n)) := by
  let X := Flow.physical T u
  have hv := valid hu hT
  let B := exp ((X.C-1)*K)
  have hs := (h.psum.add h.qsum).mul_left B
  let F := fun (w : ℝ × ℝ) n => (1-high K w.1 n) * f w.2 n
  have ht (n : ℕ) : Tendsto (fun w => F w n) (terminalStrip T) (𝓝 (g n)) := by
    apply ((hf n).comp strip_snd).congr'
    have he := (strip_fst (T := T)).eventually_lt_const (div_pos hK (freq_pos n))
    filter_upwards [he] with w hw
    have hn := (lt_div_iff₀ (freq_pos n)).mp hw
    simp only [Function.comp_apply,F,high,ite_eq_right hn.not_gt,sub_zero,one_mul]
  apply tendsto_tsum_of_dominated_convergence (f := F) hs ht
  filter_upwards [(strip_snd (T := T)).eventually
    (eventually_mem_set.mpr (Ico_mem_nhdsLT hT)),strip_inside] with w hw hi n
  change ‖(1-high K w.1 n) * f w.2 n‖ ≤ B * (p n^2 + q n^2)
  rw [high]
  split_ifs with hn
  · simp only [sub_self,zero_mul,norm_zero]
    exact mul_nonneg (exp_pos _).le (add_nonneg (sq_nonneg _) (sq_nonneg _))
  · rw [sub_zero,one_mul]
    have h₀ := (fixed_limit_compare hv n hw (h.coord n).1 (h.coord n).2).1
    refine ((hb _ hw _).trans h₀).trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr ?_) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    rw [mul_assoc,mul_comm (freq n)]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (show T-w.2 ≤ w.1 by linarith only [hi])
        (freq_pos n).le).trans (le_of_not_gt hn)) (sub_nonneg.mpr hv.C_ge)

def lowStrain (X : Flow) (K y t : ℝ) :=
  lowSum K y (fun n => (freq n * X.q n t)^2)

def lowKinetic (X : Flow) (K y t : ℝ) :=
  lowSum K y (fun n => X.p n t^2)

theorem low_strain (h : TracePair T u p q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (hK : 0 < K) :
    Tendsto (fun w => lowStrain (Flow.physical T u) K w.1 w.2)
      (terminalStrip T) (𝓝 (∑' n, p n^2)) := by
  apply low_limit h hu hT hK (f := fun t n => (freq n * coeff (u t) n)^2)
    (fun n => (h.coord n).1.pow 2)
  intro t _ n
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),Flow.e,mul_pow]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem low_kinetic (h : TracePair T u p q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (hK : 0 < K) :
    Tendsto (fun w => lowKinetic (Flow.physical T u) K w.1 w.2)
      (terminalStrip T) (𝓝 (∑' n, q n^2)) := by
  apply low_limit h hu hT hK (f := fun t n => coeff (velocity u t) n^2)
    (fun n => (h.coord n).2.pow 2)
  intro t _ n
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),Flow.e]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))

#print axioms strip_uniform
#print axioms low_limit
#print axioms low_strain
#print axioms low_kinetic

end Kirchhoff.Sharp.Virial
