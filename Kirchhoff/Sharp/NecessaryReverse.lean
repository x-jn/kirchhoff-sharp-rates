module

public import Kirchhoff.Sharp.WeakTraceModes

@[expose] public section

/-!
# Reverse propagation with the corrected modal exponent

The corrected logarithm from Jianuo Xu's NecessaryModal proof
(CC BY 4.0) controls the change in both directions. Here we retain
the lower differential estimate, which allows comparison with
terminal data at a prescribed radius.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {X : Flow} {T t : ℝ} {n : ℕ}

private theorem corrected_reverse (h : X.Valid T) (ht : t ∈ Ico 0 T) (he : 0 < X.e n 0) :
    log (X.D n 0) ≤ log (X.D n t) + (|X.b 0| + |X.b t| + X.F t) / (2 * freq n) := by
  have hi : Icc 0 t ⊆ Ico 0 T := fun _ hu => ⟨hu.1, hu.2.trans_lt ht.2⟩
  have hp (u : ℝ) (hu : u ∈ Icc 0 t) : 0 < X.e n u :=
    pos_of_mul_pos_right (he.trans_le (fixed_reverse h n h.zero (hi hu) hu.1)) (exp_pos _).le
  let c := 1 / (2 * freq n)
  let f := fun u => X.correctedLog n u + X.F u * c
  let g := fun u => X.correction (X.angleCos n u) u * X.ratio n u + X.M2 u * c
  have hd (u : ℝ) (hu : u ∈ Icc 0 t) : HasDerivWithinAt f (g u) (Icc 0 t) u :=
    ((h.corrected_deriv (hi hu) (hp _ hu)).fun_add
      ((h.F_deriv (hi hu)).mul_const c)).mono Icc_subset_Ici_self
  have hn (u : ℝ) (hu : u ∈ Icc 0 t) : 0 ≤ g u := by
    have hb : |X.correction (X.angleCos n u) u * X.ratio n u| ≤ X.M2 u * c := by
      rw [abs_mul]
      exact mul_le_mul (h.correction_bound (hi hu) (h.angle_abs (hi hu) (hp _ hu)))
        (h.ratio_abs (hi hu) (hp _ hu)) (abs_nonneg _) (h.nonneg (hi hu))
    unfold g
    linarith only [(abs_le.mp hb).1]
  have hm : MonotoneOn f (Icc 0 t) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Icc ..)
      (fun _ hu => (hd _ hu).continuousWithinAt)
      (fun _ hu => (hd _ (interior_subset hu)).mono interior_subset)
      (fun _ hu => hn _ (interior_subset hu))
  have hh := hm (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1
  have hb (u : ℝ) (hu : u ∈ Icc 0 t) : |X.b u * X.ratio n u| ≤ |X.b u| * c := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h.ratio_abs (hi hu) (hp _ hu)) (abs_nonneg _)
  unfold f Flow.correctedLog at hh
  rw [h.F_zero,zero_mul,add_zero] at hh
  rw [← mul_one_div]
  change log (X.D n 0) ≤ log (X.D n t) + (|X.b 0| + |X.b t| + X.F t) * c
  linarith only [hh, (abs_le.mp (hb t (right_mem_Icc.mpr ht.1))).2,
    (abs_le.mp (hb 0 (left_mem_Icc.mpr ht.1))).1]

theorem sharp_reverse (h : X.Valid T) (n : ℕ) (ht : t ∈ Ico 0 T) :
    X.e n 0 ≤ X.C * X.e n t * exp ((|X.b 0| + |X.b t| + X.F t) / (2 * freq n)) := by
  have hC := zero_lt_one.trans_le h.C_ge
  have he := X.e_nonneg n t
  rcases (X.e_nonneg n 0).eq_or_lt with hz|hp
  · rw [← hz]
    positivity
  have hpt := pos_of_mul_pos_right (hp.trans_le (fixed_reverse h n h.zero ht ht.1)) (exp_pos _).le
  have hh := exp_le_exp.mpr (corrected_reverse h ht hp)
  rw [exp_log (h.D_pos h.zero hp), exp_add, exp_log (h.D_pos ht hpt)] at hh
  apply (h.D_comparison n h.zero).1.trans
  apply (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_right
    (h.D_comparison n ht).2 (exp_pos _).le)) (sqrt_nonneg _)).trans
  rw [← mul_assoc, ← mul_assoc, Real.mul_self_sqrt hC.le]

#print axioms sharp_reverse

end Kirchhoff.Sharp
