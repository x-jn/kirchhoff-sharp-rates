module

public import Kirchhoff.Sharp.ScheduleIterSquare
public import Kirchhoff.Sharp.ScheduleIterNormalize
public import Kirchhoff.Sharp.ScheduleIterWindow

@[expose] public section

/-!
# Duration profiles for the whole iterated logarithmic family

The shift, the two geometric constants and all tail comparisons hold
for a single choice at each depth and exponent. The statement concerns
only the spectral window, the scalar transfer test and the clock.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Gevrey

theorem iter_schedule_square_exists {q : ℝ} (hq : 1 < q) (n : ℕ) (a : ℝ) (ha : 1 < a) :
    ∃ S : Shift, S.Square a ∧ Window a S (iterWeight q n) ∧
      ∃ L : ℝ, tower n < L ∧ ∃ c > 0, ∃ C > 0, ∀ j : ℕ,
        c * (logFloor^[n] (L+j))^(1-q) ≤ ∑' k : ℕ, S.w (j+k) ∧
        (∑' k : ℕ, S.w (j+k)) ≤ C * (logFloor^[n] (L+j))^(1-q) := by
  obtain ⟨L,hL,D,hD,S,hg,hw⟩ := Schedule.normalize_iter ha hq n
  have hL₁ := (one_le_tower n).trans hL.le
  obtain ⟨_, c, hc, C, hC, hb⟩ := iterWait_tail hL hq
  refine ⟨S, Schedule.iter_square ha hg hL₁ hD hq n hw,
    Schedule.iter_window ha hL₁ hq.le hD hw, L, hL, D*c, by positivity, D*C, by positivity, ?_⟩
  intro j
  simp_rw [hw]
  rw [tsum_mul_left, mul_assoc, mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left (hb j).1 hD.le, mul_le_mul_of_nonneg_left (hb j).2 hD.le⟩

end Kirchhoff.Sharp

