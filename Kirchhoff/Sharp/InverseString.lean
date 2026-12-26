module

public import Kirchhoff.Sharp.Core
public import Kirchhoff.Sharp.InverseLevelDomain
public import Kirchhoff.Sharp.InverseSampled

@[expose] public section

/-!
# The sampled clock for the unforced classical string

The scalar weight criterion alone supplies an actual solution matching
the universal inverse and integral estimates, including at jumps.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Gevrey

theorem sampled_string :
    ∃ a : ℝ, 1 < a ∧ a < 18/5 ∧ ∀ L : Shift, L.Square a →
      ∀ φ : ℝ → ℝ, Window a L φ → SampledNecessity φ ∧
      ∃ T u₀ u₁ u f g d i, Outcome φ T u₀ u₁ u f g ∧ Bands a L.w T u d i ∧
        Correspondence a φ T u d i ∧ SampledRates φ T u :=
  square_realization.sampled

theorem natural_sampled_string :
    ∃ a : ℝ, 1 < a ∧ a < 18/5 ∧ ∀ φ : ℝ → ℝ, 0 < φ 1 → NaturalWeight φ →
      SampledNecessity φ ∧ ∃ T u₀ u₁ u f g d i, Outcome φ T u₀ u₁ u f g ∧
        Correspondence a (physicalWeight φ) T u d i ∧ SampledRates φ T u :=
  square_realization.natural_sampled

#print axioms sampled_string
#print axioms natural_sampled_string

end Kirchhoff.Sharp
