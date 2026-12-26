module

public import Kirchhoff.Sharp.ScheduleIterDefs

@[expose] public section

/-!
# Dilation estimates for finite products of iterated logarithms

The floor makes all comparisons uniform down to the initial generation.
Each new logarithm adds at most one power to the dilation bound.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Filter

variable {q D x y : ℝ}

theorem logFloor_scale (hD : 1 ≤ D) (h : y ≤ D * x) :
    logFloor y ≤ D * logFloor x := by
  have hD₀ := zero_lt_one.trans_le hD
  have hmax : max (exp 1) y ≤ D * max (exp 1) x :=
    max_le ((le_max_left _ _).trans (le_mul_of_one_le_left
      ((exp_pos _).le.trans (le_max_left _ _)) hD))
      (h.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hD₀.le))
  have ht := Real.log_le_log ((exp_pos _).trans_le (le_max_left _ _)) hmax
  rw [Real.log_mul hD₀.ne' ((exp_pos _).trans_le (le_max_left _ _)).ne'] at ht
  apply ht.trans
  change log D + logFloor x ≤ _
  linarith only [Real.log_le_sub_one_of_pos hD₀,
    mul_le_mul_of_nonneg_left (one_le_logFloor x) (sub_nonneg.mpr hD)]

theorem logFloor_tendsto : Tendsto logFloor atTop atTop := by
  refine Real.tendsto_log_atTop.congr' ?_
  filter_upwards [eventually_ge_atTop (exp 1)] with x hx
  exact (logFloor_eq hx).symm

theorem iterFactor_mono (hq : 1 ≤ q) (n : ℕ) (hx : 0 < x) (hxy : x ≤ y) :
    iterFactor q n x ≤ iterFactor q n y := by
  induction n generalizing x y with
  | zero => exact Real.rpow_le_rpow hx.le hxy (sub_nonneg.mpr hq)
  | succ n ih =>
    rw [iterFactor, iterFactor]
    have hl := logFloor_mono hxy
    exact mul_le_mul hl (ih (logFloor_pos _) hl)
      (iterFactor_pos (logFloor_pos _) q n).le (logFloor_pos _).le

theorem iter_den_scale (hq : 1 ≤ q) (n : ℕ) (hD : 1 ≤ D)
    (hx : 0 < x) (hy : 0 < y) (h : y ≤ D*x) :
    y * iterFactor q n y ≤ D ^ (q + n) * (x * iterFactor q n x) := by
  have hD₀ := zero_lt_one.trans_le hD
  induction n generalizing x y with
  | zero =>
    rw [iterFactor, iterFactor, Nat.cast_zero, add_zero, mul_comm y, mul_comm x,
      ← Real.rpow_add_one hy.ne', ← Real.rpow_add_one hx.ne', sub_add_cancel,
      ← Real.mul_rpow hD₀.le hx.le]
    exact Real.rpow_le_rpow hy.le h (zero_lt_one.trans_le hq).le
  | succ n ih =>
    rw [iterFactor, iterFactor]
    have hl := ih (logFloor_pos x) (logFloor_pos y) (logFloor_scale hD h)
    apply (mul_le_mul h hl (mul_pos (logFloor_pos y)
      (iterFactor_pos (logFloor_pos y) q n)).le (mul_pos hD₀ hx).le).trans_eq
    rw [Nat.cast_succ, ← add_assoc, Real.rpow_add_one hD₀.ne']
    ring

end Kirchhoff.Sharp

