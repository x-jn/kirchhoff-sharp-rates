module

public import Kirchhoff.Sharp.ScheduleDouble
public import Kirchhoff.Sharp.ScheduleIterSquare

@[expose] public section

/-!
# The first iterated logarithm under the quadratic test

This statement keeps the original two different positive logarithmic
shifts in the spectral weight. All q > 1 are admitted.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Gevrey

theorem iterWait_one {L : ℝ} (hL : exp 1 ≤ L) (q : ℝ) (j : ℕ) :
    iterWait L q 1 j = doubleWait L q j := by
  have h := hL.trans (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) j))
  have hp := Real.log_pos ((Real.one_lt_exp_iff.mpr zero_lt_one).trans_le h)
  rw [iterWait, doubleWait, iterFactor, iterFactor, logFloor_eq h, mul_comm (log (L+j)),
    ← Real.rpow_add_one hp.ne', sub_add_cancel]

theorem double_schedule_square_exists {q : ℝ} (hq : 1 < q) (a : ℝ) (ha : 1 < a) :
    ∃ S : Shift, S.Square a ∧ Window a S (doubleWeight q) ∧
      ∃ L : ℝ, 1 < L ∧ ∃ c > 0, ∃ C > 0, ∀ j : ℕ,
        c * log (L+j)^(1-q) ≤ ∑' k : ℕ, S.w (j+k) ∧
        (∑' k : ℕ, S.w (j+k)) ≤ C * log (L+j)^(1-q) := by
  obtain ⟨L, hL, D, hD, S, hg, hw⟩ := Schedule.normalize_double ha hq
  have hL₁ := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hL
  have hs := Schedule.iter_square ha hg hL₁.le hD hq 1 (by
    intro j
    rw [iterWait_one hL]
    exact hw j)
  obtain ⟨_, c, hc, C, hC, hb⟩ := doubleWait_tail hL₁ hq
  refine ⟨S, hs, normalized_double_window ha hL hD hw,
    L, hL₁, D*c, by positivity, D*C, by positivity, ?_⟩
  intro j
  simp_rw [hw]
  rw [tsum_mul_left, mul_assoc, mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left (hb j).1 hD.le,
    mul_le_mul_of_nonneg_left (hb j).2 hD.le⟩

end Kirchhoff.Sharp

