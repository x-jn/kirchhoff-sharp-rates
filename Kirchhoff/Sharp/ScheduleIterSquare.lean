module

public import Kirchhoff.Sharp.ScheduleSquareTest
public import Kirchhoff.Sharp.ScheduleIterScale

@[expose] public section

/-!
# The quadratic criterion at every fixed logarithmic depth

At depth zero a fixed exponential dominates the power. For one more
logarithm set x = log y. For large y the value c y exceeds exp(x/2).
Monotonicity then reduces the new estimate to the preceding depth.
-/

noncomputable section
namespace Kirchhoff.Sharp.Schedule

open Real Filter Gevrey

variable {q L D a : ℝ} {S : Shift}

theorem iter_exponential (hq : 1 < q) (n : ℕ) :
    ExponentialTest (iterFactor q n) := by
  induction n with
  | zero =>
    intro c hc ε hε
    have h := (isLittleO_rpow_exp_pos_mul_atTop q (mul_pos hc (sub_pos.mpr hq))).bound hε
    filter_upwards [h, eventually_gt_atTop (0:ℝ)] with y hexp hy
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hexp
    rw [iterFactor, iterFactor, mul_comm y, ← Real.rpow_add_one hy.ne', sub_add_cancel,
      Real.rpow_def_of_pos (exp_pos _), Real.log_exp,
      show c * y * (q-1) = c * (q-1) * y by ring]
    exact hexp
  | succ n ih =>
    intro c hc ε hε
    have ht : Tendsto (fun y : ℝ => c*y) atTop atTop := tendsto_id.const_mul_atTop hc
    filter_upwards [logFloor_tendsto.eventually
      (ih (1/2) (by norm_num) (ε*c) (mul_pos hε hc)),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (-2 * log c)),
      eventually_ge_atTop (exp 1), ht.eventually (eventually_ge_atTop 1)]
        with y hih hlog hy hcy
    have hy₀ := (exp_pos _).trans_le hy
    have hm : exp (1/2 * logFloor y) ≤ c*y := by
      apply (Real.le_log_iff_exp_le (mul_pos hc hy₀)).mp
      rw [logFloor_eq hy, Real.log_mul hc.ne' hy₀.ne']
      linarith only [hlog]
    have hmajor := iterFactor_mono hq.le n (exp_pos _) hm
    rw [iterFactor, iterFactor, logFloor_eq (Real.exp_le_exp.mpr hcy), Real.log_exp]
    apply (mul_le_mul_of_nonneg_left (hih.trans
      (mul_le_mul_of_nonneg_left hmajor (mul_pos hε hc).le)) hy₀.le).trans_eq
    ring

theorem iter_square (ha : 1 < a) (hg : 1 < a * S.d)
    (hL : 1 ≤ L) (hD : 0 < D) (hq : 1 < q) (n : ℕ)
    (hw : ∀ j, S.w j = D * iterWait L q n j) :
    S.Square a := by
  have hL₀ := zero_lt_one.trans_le hL
  apply square_of_factor (A := iterFactor q n) ha hg hL hD hw
  · exact fun x hx => iterFactor_pos (hL₀.trans_le hx) _ _
  · exact fun _ hx _ _ hxy => iterFactor_mono hq.le n (hL₀.trans_le hx) hxy
  · exact iter_exponential hq n

end Kirchhoff.Sharp.Schedule

