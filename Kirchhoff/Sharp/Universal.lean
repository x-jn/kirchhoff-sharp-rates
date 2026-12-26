module

public import Kirchhoff.Sharp.Iterated
public import Kirchhoff.Sharp.PeriodicPhysical

@[expose] public section

/-!
# The physical weight and the continuous integral

The same ratio, state and partition serve at every fixed sampling scale.
There is no measurability assumption on the discrete statement. In the
continuous conclusion we require monotonicity only on a final interval.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Set Filter Gevrey Necessary MeasureTheory
open scoped Topology

/-- A single ratio for all admissible weights. The sequence of waiting
times is determined by a scalar test before any wave is chosen. -/
theorem SquareRealization.general (H : SquareRealization) :
    ∃ a : ℝ, 1 < a ∧ a < 18/5 ∧ ∀ L : Shift, L.Square a →
      ∀ φ : ℝ → ℝ, Window a L φ →
      ∃ T u₀ u₁ u f g d i, Outcome φ T u₀ u₁ u f g ∧
        Bands a L.w T u d i ∧ Correspondence a φ T u d i := by
  obtain ⟨a,ha,hu,h⟩ := H
  refine ⟨a,ha,hu,?_⟩
  intro L hL φ hW
  obtain ⟨T,u₀,u₁,u,f,g,d,i,ho,hb⟩ := h L hL φ hW
  exact ⟨T,u₀,u₁,u,f,g,d,i,ho,hb,hb.correspondence ha ho.breakdown.positive hW⟩

/-- No particular grid, auxiliary schedule, or regularity of the weight
is part of the input. Spectral conditions use its exact original values. -/
theorem SquareRealization.natural (H : SquareRealization) :
    ∃ a : ℝ, 1 < a ∧ a < 18/5 ∧ ∀ φ : ℝ → ℝ, 0 < φ 1 → NaturalWeight φ →
      ∃ T u₀ u₁ u f g d i, Outcome φ T u₀ u₁ u f g ∧
        Correspondence a (physicalWeight φ) T u d i := by
  obtain ⟨a,ha,hu,h⟩ := H.general
  refine ⟨a,ha,hu,?_⟩
  intro φ hp hn
  obtain ⟨S,hS,hw⟩ := hn.physical hp ha
  obtain ⟨T,u₀,u₁,u,f,g,d,i,ho,_,hc⟩ := h S hS _ hw
  exact ⟨T,u₀,u₁,u,f,g,d,i,ho.congr (Eventually.of_forall (physicalWeight_freq φ)),hc⟩

#print axioms SquareRealization.general
#print axioms SquareRealization.natural

end Kirchhoff.Sharp
