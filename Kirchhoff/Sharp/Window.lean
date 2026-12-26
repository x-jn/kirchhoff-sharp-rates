module

public import Kirchhoff.Gevrey.Shift
public import Kirchhoff.Sharp.Basic

@[expose] public section
noncomputable section
namespace Kirchhoff.Sharp

open Gevrey

/-- Comparison on every fixed multiplicative window permits choosing
the integer dilation after the waiting parameters. -/
def Window (a : ℝ) (L : Shift) (φ : ℝ → ℝ) : Prop :=
  ∀ V > 0, ∀ U > 0, ∃ c > 0, ∃ C > 0, ∀ (j : ℕ) (x : ℝ),
    V * a^j ≤ x → x ≤ U * a^j →
    c * (a^j * L.w j) ≤ φ x ∧ φ x ≤ C * (a^j * L.w j)

/-- Admissibility depends only on the scalar weight. -/
def Admissible (φ : ℝ → ℝ) : Prop :=
  ∀ a : ℝ, 1 < a → ∃ L : Shift, L.Good a ∧ Window a L φ

end Kirchhoff.Sharp
