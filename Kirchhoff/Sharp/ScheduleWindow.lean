module

public import Kirchhoff.Sharp.SchedulePower
public import Kirchhoff.Sharp.Window
public import Kirchhoff.Gevrey.ShiftCompare
public import Kirchhoff.Sharp.FarGeometric

@[expose] public section

/-!
# Real-power weights on the integer frequency windows

The ratio bounds are uniform in the generation. The spectral comparison
allows any fixed lower and upper dilation factors after profile selection.
It applies directly to the rounded integer frequencies.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Gevrey

namespace Schedule.Good

variable {a γ b L : ℝ}

/-- The shift is a parameter of the clock alone. -/
def toShift (h : Good a γ b L) : Shift where
  w := duration a γ b L
  d := a ^ (γ / 2 - 1)
  initial := duration_zero a γ b h.shift
  positive := h.pos
  decreasing := h.antitone
  step := h.lower
  sums := h.summable

theorem window (h : Good a γ b L) : Window a h.toShift (weight γ b) := by
  intro V hV U hU
  let D := log (exp 1 + U) / L + log a
  let F := L + (1+|log V|)/log a
  have hL := h.shift
  have ha := zero_lt_one.trans h.growth
  have hlog := Real.log_pos h.growth
  have hp : 0 < log (exp 1 + U) :=
    Real.log_pos ((Real.one_lt_exp_iff.mpr zero_lt_one).trans (lt_add_of_pos_right _ hU))
  have hD : 0 < D := by unfold D; positivity
  have hF : 0 < F := by unfold F; positivity
  let m := min ((F⁻¹) ^ b) (D ^ b)
  let M := max ((F⁻¹) ^ b) (D ^ b)
  have hm : 0 < m := by unfold m; positivity
  have hM : 0 < M := by unfold M; positivity
  refine ⟨V ^ γ * m * L ^ b, by positivity, U ^ γ * M * L ^ b, by positivity, ?_⟩
  intro j x hl hu
  have hx := (mul_pos hV (pow_pos ha j)).trans_le hl
  obtain ⟨hs, ht⟩ := Scale.log_compare h.growth hL hV hU hl hu
  have hs' : F⁻¹ * (L + j) ≤ log (exp 1 + x) := (inv_mul_le_iff₀ hF).mpr hs
  obtain ⟨hp₁, hp₂⟩ := power_bounds (inv_pos.mpr hF) hD (by positivity) hs' ht b
  have hx₁ := Real.rpow_le_rpow (mul_pos hV (pow_pos ha j)).le hl h.positive.le
  have hx₂ := Real.rpow_le_rpow hx.le hu h.positive.le
  rw [Real.mul_rpow hV.le (by positivity)] at hx₁
  rw [Real.mul_rpow hU.le (by positivity)] at hx₂
  have he (c d : ℝ) : c * d * L ^ b * (a ^ j * h.toShift.w j) =
      c * (a ^ j) ^ γ * (d * (L+j) ^ b) := by
    change c * d * L ^ b * (a ^ j * duration a γ b L j) = _
    rw [profile_eq ha hL, mul_assoc _ (L ^ b),
      mul_div_cancel₀ _ (Real.rpow_pos_of_pos hL b).ne', mul_mul_mul_comm]
  rw [he, he, weight]
  have hlo : 0 ≤ m * (L+j) ^ b := by positivity
  exact ⟨mul_le_mul hx₁ hp₁ hlo (by positivity),
    mul_le_mul hx₂ hp₂ (hlo.trans hp₁) (by positivity)⟩

end Schedule.Good

/-- The same shift gives the spectral comparison, the far-transfer
budget and a geometric upper bound on the physical tail. -/
theorem schedule_exists {γ : ℝ} (hγ : 0 < γ) (hγ' : γ < 1) (b : ℝ)
    (a : ℝ) (ha : 1 < a) :
    ∃ L : Shift, L.Good a ∧ Window a L (weight γ b) ∧
      ∃ R < 1, ∀ j, L.w (j+1) ≤ L.w j * R := by
  obtain ⟨L, h⟩ := Schedule.choose ha hγ hγ' b
  exact ⟨h.toShift, Shift.cap_of_geometric (L := h.toShift) ha h.lower_growth
    h.contraction h.upper, h.window, _, h.contraction, h.upper⟩

theorem weight_admissible {γ : ℝ} (hγ : 0 < γ) (hγ' : γ < 1) (b : ℝ) :
    Admissible (weight γ b) := by
  intro a ha
  obtain ⟨L, hL, hW, _⟩ := schedule_exists hγ hγ' b a ha
  exact ⟨L, hL, hW⟩

end Kirchhoff.Sharp

