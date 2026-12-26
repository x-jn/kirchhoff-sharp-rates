module

public import Kirchhoff.Sharp.ScheduleDoubleCap
public import Kirchhoff.Sharp.ScheduleDoubleNormalize
public import Kirchhoff.Sharp.ScheduleDoubleWeight

@[expose] public section

/-!
# The iterated logarithmic example

One shift simultaneously verifies the physical frequency window,
the relative-tail criterion and both sides of the time comparison.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Gevrey

variable {a q L D : ℝ} {S : Shift}

theorem normalized_double_window (ha : 1 < a) (hL : exp 1 ≤ L)
    (hD : 0 < D) (hw : ∀ j, S.w j = D * doubleWait L q j) :
    Window a S (doubleWeight q) := by
  intro V hV U hU
  obtain ⟨c, hc, C, hC, hw'⟩ := Schedule.double_weight_compare ha hL q hV hU
  refine ⟨c / D, by positivity, C / D, by positivity, ?_⟩
  intro j x hl hu
  have he (v : ℝ) : v / D * (a^j * S.w j) = v * (a^j * doubleWait L q j) := by
    rw [hw, mul_left_comm (a^j), ← mul_assoc, div_mul_cancel₀ _ hD.ne']
  rw [he, he]
  exact hw' j x hl hu

theorem double_schedule_exists (hq : 2 < q) (a : ℝ) (ha : 1 < a) :
    ∃ S : Shift, S.Good a ∧ Window a S (doubleWeight q) ∧
      ∃ L : ℝ, 1 < L ∧ ∃ c > 0, ∃ C > 0, ∀ j : ℕ,
        c * log (L+j)^(1-q) ≤ ∑' k : ℕ, S.w (j+k) ∧
        (∑' k : ℕ, S.w (j+k)) ≤ C * log (L+j)^(1-q) := by
  have hq₁ : 1 < q := by linarith
  obtain ⟨L, hL, D, hD, S, hg, hw⟩ := Schedule.normalize_double ha hq₁
  have hL₁ := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hL
  obtain ⟨_, c, hc, C, hC, hb⟩ := doubleWait_tail hL₁ hq₁
  refine ⟨S, Schedule.double_cap ha hg hL₁ hq hD hw, normalized_double_window ha hL hD hw,
    L, hL₁, D*c, by positivity, D*C, by positivity, ?_⟩
  intro j
  simp_rw [hw]
  rw [tsum_mul_left, mul_assoc, mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left (hb j).1 hD.le,
    mul_le_mul_of_nonneg_left (hb j).2 hD.le⟩

theorem double_admissible (hq : 2 < q) : Admissible (doubleWeight q) := by
  intro a ha
  obtain ⟨S, hg, hw, _⟩ := double_schedule_exists hq a ha
  exact ⟨S, hg, hw⟩

end Kirchhoff.Sharp

