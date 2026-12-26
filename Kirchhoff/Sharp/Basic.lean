module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Kirchhoff.Sharp

open Filter Real

/-- Comparison with fixed positive constants on a filter. -/
def Comparable {α : Type*} (l : Filter α) (f g : α → ℝ) : Prop :=
  ∃ m > 0, ∃ M > 0, ∀ᶠ x in l, m * g x ≤ f x ∧ f x ≤ M * g x

def weight (γ b x : ℝ) := x ^ γ * (log (exp 1 + x)) ^ b

def rate (γ b h : ℝ) := h ^ (-1 / (1 - γ)) * (log (1 / h)) ^ (b / (1 - γ))

def ratePow (γ b p h : ℝ) :=
  h ^ (-p / (1 - γ)) * (log (1 / h)) ^ (p * b / (1 - γ))

end Kirchhoff.Sharp
