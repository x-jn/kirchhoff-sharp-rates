module

public import Kirchhoff.Sharp.InverseSampleRates
public import Kirchhoff.Sharp.Universal

@[expose] public section

/-!
# One scalar criterion for the two directions of the sampled clock

The necessary half quantifies over all smooth solutions with the data
and terminal growth hypotheses. The existence half retains the full
outcome and physical partition on one common wave.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary Gevrey MeasureTheory
open scoped Topology

theorem SquareRealization.sampled (H : SquareRealization) :
    ∃ a : ℝ, 1 < a ∧ a < 18/5 ∧ ∀ L : Shift, L.Square a →
      ∀ φ : ℝ → ℝ, Window a L φ → SampledNecessity φ ∧
      ∃ T u₀ u₁ u f g d i, Outcome φ T u₀ u₁ u f g ∧ Bands a L.w T u d i ∧
        Correspondence a φ T u d i ∧ SampledRates φ T u := by
  obtain ⟨a,ha,hu,h⟩ := H.general
  refine ⟨a,ha,hu,?_⟩
  intro L hL φ hw
  obtain ⟨T,u₀,u₁,u,f,g,d,i,ho,hb,hc⟩ := h L hL φ hw
  exact ⟨hw.sampled_necessary ha hL.growth,T,u₀,u₁,u,f,g,d,i,ho,hb,hc,
    hb.sampled_rates ha hL.growth hw ho.breakdown.smooth ho.breakdown.positive⟩

theorem NaturalWeight.sampled_necessary {φ : ℝ → ℝ} (h : NaturalWeight φ)
    (hp : 0 < φ 1) : SampledNecessity φ := by
  obtain ⟨_,hs,hw⟩ := h.physical hp one_lt_two
  exact hw.sampled_necessary_of_eq one_lt_two hs.growth
    (fun x hx => congrArg φ (max_eq_right hx))

theorem SquareRealization.natural_sampled (H : SquareRealization) :
    ∃ a : ℝ, 1 < a ∧ a < 18/5 ∧ ∀ φ : ℝ → ℝ, 0 < φ 1 → NaturalWeight φ →
      SampledNecessity φ ∧ ∃ T u₀ u₁ u f g d i, Outcome φ T u₀ u₁ u f g ∧
        Correspondence a (physicalWeight φ) T u d i ∧ SampledRates φ T u := by
  obtain ⟨a,ha,hu,h⟩ := H.general
  refine ⟨a,ha,hu,?_⟩
  intro φ hp hn
  obtain ⟨S,hs,hw⟩ := hn.physical hp ha
  obtain ⟨T,u₀,u₁,u,f,g,d,i,ho,hb,hc⟩ := h S hs _ hw
  have he : ∀ x ≥ 1, physicalWeight φ x = φ x :=
    fun _ hx => congrArg φ (max_eq_right hx)
  exact ⟨hn.sampled_necessary hp,T,u₀,u₁,u,f,g,d,i,
    ho.congr (Eventually.of_forall (physicalWeight_freq φ)),hc,
    hb.sampled_rates_of_eq ha hs.growth hw he ho.breakdown.smooth ho.breakdown.positive⟩

#print axioms SquareRealization.sampled
#print axioms NaturalWeight.sampled_necessary
#print axioms SquareRealization.natural_sampled

end Kirchhoff.Sharp
