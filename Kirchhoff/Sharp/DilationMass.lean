module

public import Kirchhoff.Sharp.PowerBands

@[expose] public section

/-!
# Accumulated mass on time bands

The integral over one complete band is comparable to its duration times
the squared frequency. These products grow at least geometrically, so a
single completed band gives the lower bound even at an incoming seam.
-/

noncomputable section
namespace Kirchhoff.Sharp.Bands

open Gevrey Duration Real Set Filter Necessary
open scoped Topology

variable {a T : ℝ} {L : Shift} {d : ℕ → ℝ} {u : ℝ → ℝ → ℝ}
  {u₀ u₁ : ℝ → ℝ} {i : ℝ → ℕ}

private theorem start_mem (h : Bands a L.w T u d i) (j : ℕ) :
    start d j ∈ Ico 0 T :=
  ⟨by simpa only [start_zero] using (strictMono_start h.positive).monotone (Nat.zero_le j),
   (start_lt_tsum h.positive h.total.summable j).trans_eq h.total.tsum_eq⟩

private theorem one_band (h : Bands a L.w T u d i)
    (hv : (Flow.physical T u).Valid T) (j : ℕ) :
    ∃ v ∈ Ico 0 T, i v = j ∧
      (Flow.physical T u).F (start d (j+1)) - (Flow.physical T u).F (start d j) =
        Z (1/2) u v * d j := by
  let X := Flow.physical T u
  have h₀ := (h.start_mem j).1
  have h₁ := (h.start_mem (j+1)).2
  have hlt := strictMono_start h.positive (Nat.lt_succ_self j)
  have hi : Icc (start d j) (start d (j+1)) ⊆ Ico 0 T :=
    fun _ ht => ⟨h₀.trans ht.1, ht.2.trans_lt h₁⟩
  have hs : Icc (start d j) (start d (j+1)) ⊆ Ici 0 := fun _ ht => (hi ht).1
  obtain ⟨v,hv',he⟩ := exists_hasDerivAt_eq_slope X.F X.M2 hlt
    (fun _ ht => ((hv.F_deriv (hi ht)).mono hs).continuousWithinAt)
    (fun _ ht => (hv.F_deriv (hi (Ioo_subset_Icc_self ht))).hasDerivAt
      (Ici_mem_nhds (h₀.trans_lt ht.1)))
  have hvt := hi (Ioo_subset_Icc_self hv')
  have hg := (generation_eq h.positive (h.covers _ hvt)).symm.trans
    (generation_eq h.positive ⟨hv'.1.le,hv'.2⟩)
  have hz : Z (1/2) u v = X.M2 v := by
    unfold Z X Flow.M2 Flow.physical
    rw [show (1:ℝ)/2+1/2 = 1 by norm_num,add_comm]
  refine ⟨v,hvt,hg,?_⟩
  rw [hz,he,show start d (j+1) - start d j = d j by rw [start_succ,add_sub_cancel_left],
    div_mul_cancel₀ _ (h.positive j).ne']

private theorem increments (h : Bands a L.w T u d i) (ha : 1 < a)
    (hv : (Flow.physical T u).Valid T) :
    ∃ c > 0, ∃ C > 0, ∀ j : ℕ,
      c * (L.w j * (a^j)^2) ≤ (Flow.physical T u).F (start d (j+1)) -
        (Flow.physical T u).F (start d j) ∧
      (Flow.physical T u).F (start d (j+1)) - (Flow.physical T u).F (start d j) ≤
        C * (L.w j * (a^j)^2) := by
  obtain ⟨c,hc,C,hC,ht⟩ := h.lengths
  obtain ⟨k,hk,K,hK,hm⟩ := h.moments (1/2) (by norm_num)
  refine ⟨c*k,by positivity,C*K,by positivity,?_⟩
  intro j
  obtain ⟨v,hv',hg,he⟩ := h.one_band hv j
  have hz := hm _ hv'
  rw [hg,show (4:ℝ)*(1/2) = 2 by norm_num,rpow_two] at hz
  have hw := L.positive j
  have hp := h.positive j
  have ha₀ := zero_lt_one.trans ha
  rw [he,mul_comm (Z _ _ _),mul_mul_mul_comm c,mul_mul_mul_comm C]
  exact ⟨mul_le_mul (ht j).1 hz.1 (by positivity) hp.le,
    mul_le_mul (ht j).2 hz.2 (le_trans (by positivity) hz.1) (by positivity)⟩

private theorem geometric_accumulation {Y F : ℕ → ℝ} {c C : ℝ}
    (ha : 1 < a) (hc : 0 < c) (hC : 0 < C)
    (hy : ∀ j, 0 < Y j) (hg : ∀ j, a*Y j ≤ Y (j+1) ∧ Y (j+1) ≤ a^2 * Y j)
    (hf : F 0 = 0) (hi : ∀ j, c*Y j ≤ F (j+1) - F j ∧ F (j+1) - F j ≤ C*Y j) :
    ∃ m > 0, ∃ M > 0, ∀ j : ℕ, 0 < j → m*Y j ≤ F j ∧ F (j+1) ≤ M*Y j := by
  have ha₀ := zero_lt_one.trans ha
  let A := C/(a-1)
  have hA : 0 < A := div_pos hC (sub_pos.mpr ha)
  have he : A + C = A*a := by
    unfold A
    field_simp
    ring
  have hu (j : ℕ) : F j ≤ A * Y j := by
    induction j with
    | zero => rw [hf]; exact (mul_pos hA (hy 0)).le
    | succ j ih =>
      calc
        _ ≤ (A+C)*Y j := by rw [add_mul]; linarith only [ih,(hi j).2]
        _ ≤ _ := by rw [he,mul_assoc]; exact mul_le_mul_of_nonneg_left (hg j).1 hA.le
  have hl (j : ℕ) : 0 ≤ F j := by
    induction j with
    | zero => rw [hf]
    | succ j ih => linarith only [ih,(hi j).1,mul_pos hc (hy j)]
  refine ⟨c/a^2,by positivity,A*a^2,by positivity,?_⟩
  intro j hj
  constructor
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    calc
      _ ≤ c/a^2 * (a^2 * Y n) := mul_le_mul_of_nonneg_left (hg n).2 (by positivity)
      _ = c * Y n := by field_simp
      _ ≤ _ := by linarith only [hl n,(hi n).1]
  · rw [mul_assoc]
    exact (hu _).trans (mul_le_mul_of_nonneg_left (hg j).2 hA.le)

/-- This estimate holds without the geometric upper bound on durations. -/
theorem integrated_of_step (h : Bands a L.w T u d i) (ha : 1 < a) (hg : 1 ≤ a * L.d)
    (hT : 0 < T) (hu : SmoothSolution u T u₀ u₁) :
    Comparable (𝓝[<] T) (fun t => I T u (T-t)) (fun t => L.w (i t) * (a^i t)^2) := by
  let X := Flow.physical T u
  have hv := valid hu hT
  obtain ⟨c,hc,C,hC,hi⟩ := h.increments ha hv
  let Y (j : ℕ) := L.w j * (a^j)^2
  have ha₀ := zero_lt_one.trans ha
  have hy (j) : 0 < Y j := mul_pos (L.positive j) (by positivity)
  have hratio (j : ℕ) : a * Y j ≤ Y (j+1) ∧ Y (j+1) ≤ a^2 * Y j := by
    constructor
    · calc
        _ ≤ (a * Y j) * (a * L.d) := le_mul_of_one_le_right (mul_pos ha₀ (hy j)).le hg
        _ = L.w j * L.d * (a^(j+1))^2 := by unfold Y; rw [pow_succ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (L.step j) (sq_nonneg _)
    · calc
        _ ≤ L.w j * (a^(j+1))^2 :=
          mul_le_mul_of_nonneg_right (L.decreasing (Nat.le_succ j)) (sq_nonneg _)
        _ = _ := by unfold Y; rw [pow_succ]; ring
  obtain ⟨m,hm,M,hM,he⟩ := geometric_accumulation (F := fun j => X.F (start d j))
    ha hc hC hy hratio (by rw [start_zero]; exact hv.F_zero) hi
  refine ⟨m,hm,M,hM,?_⟩
  filter_upwards [Ico_mem_nhdsLT hT, h.limit.eventually (eventually_gt_atTop 0)] with t ht hj
  have ht' := h.covers t ht
  have htI : I T u (T-t) = X.F t := by unfold I; rw [sub_sub_cancel]; rfl
  rw [htI]
  exact ⟨(he _ hj).1.trans (hv.F_mono (h.start_mem _) ht ht'.1),
    (hv.F_mono ht (h.start_mem _) ht'.2.le).trans (he _ hj).2⟩

theorem integrated (h : Bands a L.w T u d i) (ha : 1 < a) (hL : L.Good a)
    (hT : 0 < T) (hu : SmoothSolution u T u₀ u₁) :
    Comparable (𝓝[<] T) (fun t => I T u (T-t)) (fun t => L.w (i t) * (a^i t)^2) :=
  h.integrated_of_step ha hL.growth.le hT hu

#print axioms integrated_of_step
#print axioms integrated

end Kirchhoff.Sharp.Bands
