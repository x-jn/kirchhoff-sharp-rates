module

public import Kirchhoff.Sharp.InverseIterTail

@[expose] public section

/-!
# Endpoint obstruction for all finite logarithmic depths

For exponent one the primitive of the wait is the next logarithm.
Its divergence gives an obstruction at every depth, and monotonicity
in the exponent covers the lower half-line.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Filter Set
open scoped Topology

variable {n : ℕ} {L x y q : ℝ}

private theorem endpoint_derivative (hx : tower n < x) :
    HasDerivAt (log^[n+1]) (1 / (x * iterFactor 1 n x)) x := by
  induction n generalizing x with
  | zero =>
    have hx' := (one_pos.trans_le (one_le_tower 0)).trans hx
    rw [iterFactor, sub_self, Real.rpow_zero, mul_one, one_div]
    exact Real.hasDerivAt_log hx'.ne'
  | succ n ih =>
    obtain ⟨h₁, h₂⟩ := tower_step hx
    have hx' := (exp_pos _).trans h₁
    rw [iterFactor, logFloor_eq h₁.le]
    apply ((ih h₂).comp x (Real.hasDerivAt_log hx'.ne')).congr_deriv
    simp only [one_div, mul_inv_rev]

private theorem endpoint_mono (hx : 0 < x) (hxy : x ≤ y) (n : ℕ) :
    iterFactor 1 n x ≤ iterFactor 1 n y := by
  induction n generalizing x y with
  | zero => simp [iterFactor]
  | succ n ih =>
    rw [iterFactor, iterFactor]
    exact mul_le_mul (logFloor_mono hxy) (ih (logFloor_pos _) (logFloor_mono hxy))
      (iterFactor_pos (logFloor_pos _) 1 n).le (logFloor_pos _).le

private theorem endpoint_step (hL : tower n < L) (j : ℕ) :
    log^[n+1] (L + (↑(j+1):ℝ)) - log^[n+1] (L+j) ≤ iterWait L 1 n j := by
  have hx := hL.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) j))
  have hd : L + (↑(j+1) : ℝ) - (L+j) = 1 := by push_cast; ring
  obtain ⟨z, hz, h⟩ := exists_hasDerivAt_eq_slope (log^[n+1])
    (fun x => 1 / (x * iterFactor 1 n x))
    (show L+j < L+(↑(j+1):ℝ) by linarith only [hd])
    (fun _ ht => (endpoint_derivative (hx.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun _ ht => endpoint_derivative (hx.trans ht.1))
  rw [hd, div_one] at h
  have hx' := (one_pos.trans_le (one_le_tower n)).trans hx
  have hf := iterFactor_pos hx' 1 n
  rw [← h, iterWait]
  exact one_div_le_one_div_of_le (mul_pos hx' hf)
    (mul_le_mul hz.1.le (endpoint_mono hx' hz.1.le n) hf.le (hx'.trans hz.1).le)

private theorem endpoint_diverges (hL : tower n < L) : ¬ Summable (iterWait L 1 n) := by
  intro hs
  have hL' := (one_pos.trans_le (one_le_tower n)).trans hL
  have ht : Tendsto (fun j : ℕ => L + (j:ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ L tendsto_natCast_atTop_atTop
  obtain ⟨m, hm⟩ := ((iterated_log_tendsto ht (n+1)).eventually
    (eventually_gt_atTop ((∑' j, iterWait L 1 n j) + log^[n+1] L))).exists
  have hsum := (Finset.sum_le_sum (s := Finset.range m) (fun i _ => endpoint_step hL i)).trans
    (hs.sum_le_tsum _ (fun i _ => (iterWait_pos hL' 1 n i).le))
  rw [Finset.sum_range_sub (fun j : ℕ => log^[n+1] (L+j)), Nat.cast_zero, add_zero] at hsum
  exact hm.not_ge (sub_le_iff_le_add.mp hsum)

theorem iterFactor_endpoint_le (hq : q ≤ 1) (hx : 1 ≤ x) (n : ℕ) :
    iterFactor q n x ≤ iterFactor 1 n x := by
  induction n generalizing x with
  | zero =>
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith only [hq])
  | succ n ih =>
    rw [iterFactor, iterFactor]
    exact mul_le_mul_of_nonneg_left (ih (one_le_logFloor x)) (logFloor_pos _).le

theorem iterWait_summable_iff (hL : tower n < L) : Summable (iterWait L q n) ↔ 1 < q := by
  refine ⟨fun hs => ?_, fun hq => (iterWait_tail hL hq).1⟩
  by_contra! hq
  apply endpoint_diverges hL
  have hL' := (one_le_tower n).trans hL.le
  apply Summable.of_nonneg_of_le (fun j => (iterWait_pos (one_pos.trans_le hL') 1 n j).le)
    _ hs
  intro j
  have hx := hL'.trans (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) j))
  have hx' := one_pos.trans_le hx
  exact one_div_le_one_div_of_le (mul_pos hx' (iterFactor_pos hx' q n))
    (mul_le_mul_of_nonneg_left (iterFactor_endpoint_le hq hx n) hx'.le)

#print axioms iterWait_summable_iff

end Kirchhoff.Sharp
