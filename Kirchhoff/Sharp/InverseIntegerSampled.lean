module

public import Kirchhoff.Sharp.InverseIntegerCriterion
public import Kirchhoff.Sharp.InverseSampled
public import Kirchhoff.Sharp.InverseLevelDomain

@[expose] public section

/-!
# Consequences stated at integer samples

The weighted series contains the exact supplied sequence v. The
integer condition applies to every unbounded solution, and the
construction uses a single physical trajectory for all multipliers.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Gevrey

variable {v : ℕ → ℝ}

theorem integer_data_iff (v : ℕ → ℝ) (r : ℝ) (f g : ℝ → ℝ) :
    Data (integerExtension v) r f g ↔
      Summable (fun k : ℕ => exp (2*r*v (k+1)) *
        (freq k ^ 2 * coeff f k ^ 2 + coeff g k ^ 2)) := by
  simp only [Data,integerExtension_freq]

theorem IntegerWeight.sampled_necessary (h : IntegerWeight v) :
    SampledNecessity (integerExtension v) :=
  h.natural.2.sampled_necessary h.natural.1

theorem SquareRealization.integer_sampled (H : SquareRealization) (h : IntegerWeight v) :
    SampledNecessity (integerExtension v) ∧
    ∃ T u₀ u₁ u f g, Outcome (integerExtension v) T u₀ u₁ u f g ∧
      SampledRates (integerExtension v) T u := by
  obtain ⟨_,_,_,h₁⟩ := H.natural_sampled
  obtain ⟨hn,T,u₀,u₁,u,f,g,_,_,ho,_,hr⟩ := h₁ _ h.natural.1 h.natural.2
  exact ⟨hn,T,u₀,u₁,u,f,g,ho,hr⟩

#print axioms integer_data_iff
#print axioms IntegerWeight.sampled_necessary
#print axioms SquareRealization.integer_sampled

end Kirchhoff.Sharp
