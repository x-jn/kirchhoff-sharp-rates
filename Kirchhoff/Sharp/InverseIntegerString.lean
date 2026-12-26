module

public import Kirchhoff.Sharp.Core
public import Kirchhoff.Sharp.InverseIntegerClock

@[expose] public section

/-!
# Sharp rates from a condition on a sequence of spectral weights
-/

noncomputable section
namespace Kirchhoff.Sharp

theorem integer_sampled_string {v : ℕ → ℝ} (h : IntegerWeight v) :
    SampledNecessity (integerExtension v) ∧
    ∃ T u₀ u₁ u f g, Outcome (integerExtension v) T u₀ u₁ u f g ∧
      SampledRates (integerExtension v) T u :=
  square_realization.integer_sampled h

theorem integer_tail_string {v : ℕ → ℝ} (h : IntegerWeight v) :
    SampledNecessity (integerExtension v) ∧ IntegerNecessity v ∧
    ∃ T u₀ u₁ u f g, Outcome (integerExtension v) T u₀ u₁ u f g ∧
      SampledRates (integerExtension v) T u ∧ IntegerRates v T u := by
  obtain ⟨hn,T,u₀,u₁,u,f,g,ho,hr⟩ := integer_sampled_string h
  exact ⟨hn,h.integer_necessary,T,u₀,u₁,u,f,g,ho,hr,hr.integer_rates h⟩

#print axioms integer_sampled_string
#print axioms integer_tail_string

end Kirchhoff.Sharp
