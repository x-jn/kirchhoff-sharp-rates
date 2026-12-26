module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Kirchhoff.Gevrey

open Real Filter

/-- A normalized duration profile with a uniform lower step ratio. -/
structure Shift where
  w : ℕ → ℝ
  d : ℝ
  initial : w 0 = 1
  positive : ∀ j, 0 < w j
  decreasing : Antitone w
  step : ∀ j, w j * d ≤ w (j+1)
  sums : Summable w

/-- A scalar test at the fixed geometric frequency ratio a. -/
structure Shift.Good (L : Shift) (a : ℝ) : Prop where
  growth : 1 < a * L.d
  cap : ∀ Z : ℝ, 0 ≤ Z → ∀ {δ : ℝ}, 0 < δ →
    ∀ᶠ J : ℝ in atTop, ∀ l : ℕ, ∀ s : Finset ℕ,
      (∑ j ∈ s, min 1 (Z * J^2 * a^l * L.w j)) ≤ δ * (J^2 * a^l * L.w l)

namespace Shift

structure Square (L : Shift) (a : ℝ) : Prop where
  growth : 1 < a * L.d
  cap : ∀ Z : ℝ, 0 ≤ Z → ∀ {δ : ℝ}, 0 < δ →
    ∀ᶠ J : ℝ in atTop, ∀ l : ℕ, ∀ s : Finset ℕ,
      (∑ j ∈ s, min 1 ((Z * J^2 * a^l * L.w j)^2)) ≤ δ * (J^2 * a^l * L.w l)

/-- Every profile passing the linear test also passes the squared one. -/
theorem Good.square {L : Shift} {a : ℝ} (h : L.Good a) (ha : 1 < a) : L.Square a := by
  refine ⟨h.growth, ?_⟩
  intro Z hZ δ hδ
  have ha₀ := zero_lt_one.trans ha
  filter_upwards [h.cap Z hZ hδ] with J hJ l s
  apply le_trans _ (hJ l s)
  apply Finset.sum_le_sum
  intro j _
  have hw := L.positive j
  have hnon : 0 ≤ Z * J^2 * a^l * L.w j := by positivity
  rcases le_total 1 (Z * J^2 * a^l * L.w j) with h1 | h1
  · rw [min_eq_left h1]
    exact min_le_left _ _
  · rw [min_eq_right h1]
    exact (min_le_right _ _).trans (by rw [sq]; exact mul_le_of_le_one_right hnon h1)

end Shift

namespace FarSum

def profile (L : Shift) (j : ℕ) := L.w j

variable {L : Shift} {a : ℝ}

theorem profile_zero (_hL : L.Square a) : profile L 0 = 1 := L.initial

theorem profile_pos (_hL : L.Square a) (j : ℕ) : 0 < profile L j := L.positive j

theorem profile_mono (_hL : L.Square a) : Antitone (profile L) := L.decreasing

theorem profile_step (_hL : L.Square a) (j : ℕ) :
    profile L j * L.d ≤ profile L (j+1) := L.step j

end FarSum

end Kirchhoff.Gevrey
