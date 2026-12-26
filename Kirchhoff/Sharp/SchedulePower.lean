module

public import Kirchhoff.Sharp.Basic
public import Kirchhoff.Sharp.Schedule

@[expose] public section

/-!
# The physical clock at large frequencies

The shifted logarithm is used in the spectral weight even at the first
mode. A large-frequency estimate converts it to the logarithm used in the
inverse clock. The comparison is valid for either sign of the correction.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Filter

theorem window_to_powerLog {α : Type*} {l : Filter α} {X : α → ℝ} (γ b : ℝ)
    (hX : Tendsto X l atTop) :
    Comparable l (fun t => weight γ b (X t) / X t)
      (fun t => X t ^ (γ - 1) * log (X t) ^ b) := by
  refine ⟨min ((1:ℝ) ^ b) (2 ^ b), by positivity,
    max ((1:ℝ) ^ b) (2 ^ b), by positivity, ?_⟩
  filter_upwards [hX.eventually (eventually_ge_atTop (exp 1))] with t ht
  have hx : 1 < X t := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le ht
  have hp := zero_lt_one.trans hx
  have h₂ : (2:ℝ) ≤ X t := by linarith only [Real.add_one_le_exp 1, ht]
  have hlo : 1 * log (X t) ≤ log (exp 1 + X t) := by
    rw [one_mul]
    exact Real.log_le_log hp (le_add_of_nonneg_left (Real.exp_pos _).le)
  have hhi : log (exp 1 + X t) ≤ 2 * log (X t) := by
    rw [two_mul, ← Real.log_mul hp.ne' hp.ne']
    apply Real.log_le_log (by positivity)
    calc
      _ ≤ X t + X t := add_le_add_left ht _
      _ = 2 * X t := (two_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h₂ hp.le
  have h := Schedule.power_bounds zero_lt_one zero_lt_two (Real.log_pos hx) hlo hhi b
  rw [weight, Real.rpow_sub_one hp.ne', mul_div_right_comm, mul_left_comm (min _ _),
    mul_left_comm (max _ _)]
  exact ⟨mul_le_mul_of_nonneg_left h.1 (by positivity),
    mul_le_mul_of_nonneg_left h.2 (by positivity)⟩

end Kirchhoff.Sharp

