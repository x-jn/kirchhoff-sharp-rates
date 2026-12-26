module

public import Kirchhoff.Sharp.InverseIterCost
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

/-!
# Normalized logarithms of a cutoff and its spectral cost

The first logarithm detects the factor two in the logarithm of the
cost. Each further logarithm removes this factor.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter
open scoped Topology

variable {q z A : ℝ} {n : ℕ}

/-- The coefficient retained in the integrated bound. -/
def iterSlope (n : ℕ) : ℝ := if n = 0 then 2 else 1

theorem iterSlope_pos (n : ℕ) : 0 < iterSlope n := by unfold iterSlope; split <;> norm_num

private theorem factor_unit (q : ℝ) (n : ℕ) : iterFactor q n 1 = 1 := by
  have hf : logFloor 1 = 1 :=
    by rw [logFloor, max_eq_left (one_lt_exp_iff.mpr zero_lt_one).le, log_exp]
  induction n with
  | zero => simp [iterFactor]
  | succ n ih => rw [iterFactor,hf,ih,one_mul]

private theorem log_factor_limit (hq : 1 < q) (n : ℕ) :
    Tendsto (fun x => log (iterFactor q (n+1) x) / log x) atTop (𝓝 0) := by
  have ht : Tendsto (fun x => log (log x) / log x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop
  have hu := ht.const_mul (1 + (|q-1| + n))
  rw [mul_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [eventually_gt_atTop 1] with x hx
    exact div_nonneg (Real.log_nonneg (iterFactor_one_le_of_one_le hx.le hq.le _))
      (Real.log_pos hx).le
  filter_upwards [eventually_gt_atTop (exp 1)] with x hx
  have hx' := (one_lt_exp_iff.mpr zero_lt_one).trans hx
  have hl : 1 ≤ log x := by simpa only [log_exp] using log_le_log (exp_pos 1) hx.le
  have hl' := one_pos.trans_le hl
  have hb := iterFactor_log_increment one_pos hl q n
  rw [log_one, factor_unit, log_one, sub_zero, sub_zero] at hb
  rw [iterFactor, logFloor_eq hx.le, log_mul hl'.ne' (iterFactor_pos hl' q n).ne',
    ← mul_div_assoc, add_mul, one_mul]
  exact div_le_div_of_nonneg_right (add_le_add_right hb _) (Real.log_pos hx').le

theorem iterCost_log (hq : 1 < q) (hz : 0 < z) (n : ℕ) :
    Tendsto (fun x => log (z * (x * iterWeight q n x)) / log x) atTop (𝓝 2) := by
  have h := ((Real.tendsto_log_atTop.const_div_atTop (log z)).add_const 2).sub
    (log_factor_limit hq n)
  rw [zero_add, sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hp := one_pos.trans hx
  have hw := iterWeight_pos hp q n
  have hl := log_pos hx
  rw [log_mul hz.ne' (mul_pos hp hw).ne', log_mul hp.ne' hw.ne', iterWeight_factor,
    log_div hp.ne' (iterFactor_pos hp q (n+1)).ne']
  field_simp
  ring

theorem iterLog_ratio_succ {X : ℝ → ℝ} {B : ℝ}
    (ht : Tendsto (fun x => log^[n] (X x) / log^[n] x) atTop (𝓝 B)) (hB : 0 < B) :
    Tendsto (fun x => log^[n+1] (X x) / log^[n+1] x) atTop (𝓝 1) := by
  have hi : Tendsto (fun x => log^[n] x) atTop atTop := iterated_log_tendsto tendsto_id _
  have hc := Comparable.of_tendsto_div (f := fun x => log^[n] (X x)) hB
    (hi.eventually (eventually_gt_atTop 0)) ht
  simp only [Function.iterate_succ_apply']
  apply log_moment_ratio hi
  simpa only [Real.rpow_one] using hc

theorem iterLog_ratio_mul (hA : 0 < A) (n : ℕ) :
    Tendsto (fun x => log^[n+1] (A*x) / log^[n+1] x) atTop (𝓝 1) := by
  induction n with
  | zero =>
    apply iterLog_ratio_succ (X := fun x => A*x) _ hA
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp [hx.ne']
  | succ n ih => exact iterLog_ratio_succ (X := fun x => A*x) ih one_pos

theorem iterLog_ratio_cost (hq : 1 < q) (hz : 0 < z) (n : ℕ) :
    Tendsto (fun x => log^[n+1] (z * (x * iterWeight q n x)) / log^[n+1] x)
      atTop (𝓝 (iterSlope n)) := by
  suffices ∀ k : ℕ, Tendsto
      (fun x => log^[k+1] (z * (x * iterWeight q n x)) / log^[k+1] x)
      atTop (𝓝 (iterSlope k)) from this n
  intro k
  induction k with
  | zero => simpa only [iterSlope, ite_true, zero_add, Function.iterate_one] using iterCost_log hq hz n
  | succ k ih =>
    rw [iterSlope, ite_eq_right (Nat.succ_ne_zero k)]
    exact iterLog_ratio_succ (X := fun x => z * (x * iterWeight q n x)) ih (iterSlope_pos k)

theorem iterWeight_adjusted_limit {X : ℝ → ℝ} {B : ℝ} (hq : 1 < q) (hB : 0 < B)
    (ht : Tendsto (fun x => log^[n+1] (X x) / log^[n+1] x) atTop (𝓝 B)) :
    Tendsto (fun x => costTail (fun y => y * iterWeight q n y) x * (log^[n+1] (X x))^(q-1))
      atTop (𝓝 (2 / (q-1) * B^(q-1))) := by
  have hu := (iterWeight_cost_limit hq n).mul (ht.rpow_const (p := q-1) (Or.inl hB.ne'))
  apply hu.congr'
  filter_upwards [eventually_gt_atTop (tower (n+1)), ht.eventually_const_lt hB] with x hx hy
  have hl := one_pos.trans (iter_log_one_lt hx)
  have hy' := (div_pos_iff_of_pos_right hl).mp hy
  have hp := Real.rpow_pos_of_pos hl (q-1)
  rw [Real.div_rpow hy'.le hl.le, mul_assoc, mul_div_cancel₀ _ hp.ne']

#print axioms iterLog_ratio_cost
#print axioms iterWeight_adjusted_limit

end Kirchhoff.Sharp
