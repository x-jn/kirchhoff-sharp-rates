module

public import Kirchhoff.Sharp.Universal
public import Kirchhoff.Gevrey.ScaleFull
public import Kirchhoff.Gevrey.PatternCertified
public import Kirchhoff.Sharp.NecessaryRates

@[expose] public section

/-!
# Realization on the classical unforced string

The first result retains the convergence in the weak topology.
The other statements use only its energy coordinates, so the independent
statement can be read without the graph-space construction.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Gevrey Necessary Set Filter
open scoped Topology

theorem realization_with_trace :
    ∃ a : ℝ, 1 < a ∧ a < 18/5 ∧ ∀ L : Shift, L.Square a →
      ∀ φ : ℝ → ℝ, Window a L φ →
      ∃ T u₀ u₁ u f g d i, ∃ h : Outcome φ T u₀ u₁ u f g,
        Bands a L.w T u d i ∧
          FixedTerminal.Profile (1/2000) (1001/2000) T u f g
            h.breakdown.smooth.energy_domains := by
  obtain ⟨a,ha,hu,h⟩ := Scale.full Gevrey.supply
  exact ⟨a,ha,hu, fun L hL φ hφ => physical_outcome (h L hL φ hφ)⟩

/-- A common frequency ratio, chosen before the weight or any of its constants. -/
theorem square_realization : SquareRealization := by
  obtain ⟨a,ha,hu,h⟩ := realization_with_trace
  refine ⟨a,ha,hu,?_⟩
  intro L hL φ hφ
  obtain ⟨T,u₀,u₁,u,f,g,d,i,ho,hb,_⟩ := h L hL φ hφ
  exact ⟨T,u₀,u₁,u,f,g,d,i,ho,hb⟩

/-- The original linear test also suffices. -/
theorem realization : Realization := square_realization.linear

/-- One grid ratio, one physical partition, and all sampling scales. -/
theorem general_string :
    ∃ a : ℝ, 1 < a ∧ a < 18/5 ∧ ∀ L : Shift, L.Square a →
      ∀ φ : ℝ → ℝ, Window a L φ →
      ∃ T u₀ u₁ u f g d i, Outcome φ T u₀ u₁ u f g ∧
        Bands a L.w T u d i ∧ Correspondence a φ T u d i :=
  square_realization.general

/-- Apply the intrinsic criterion directly to the physical weight. -/
theorem natural_string :
    ∃ a : ℝ, 1 < a ∧ a < 18/5 ∧ ∀ φ : ℝ → ℝ, 0 < φ 1 → NaturalWeight φ →
      ∃ T u₀ u₁ u f g d i, Outcome φ T u₀ u₁ u f g ∧
        Correspondence a (physicalWeight φ) T u d i :=
  square_realization.natural

/-- All positive powers below one and arbitrary real logarithmic corrections. -/
theorem power_log_string (γ b : ℝ) (hγ : 0 < γ) (hγ' : γ < 1) :
    ∃ T u₀ u₁ u f g,
      Outcome (weight γ b) T u₀ u₁ u f g ∧
      Throughout (OrderThreshold γ b) T u₀ u₁ u f g ∧ Rates γ b T u :=
  realization.power_log γ hγ hγ' b

/-- Every real Gevrey order greater than one, with one wave for all moments. -/
theorem gevrey_string (s : ℝ) (hs : 1 < s) :
    ∃ T u₀ u₁ u f g,
      Outcome (fun x : ℝ => x ^ (1/s:ℝ)) T u₀ u₁ u f g ∧
      Throughout (GevreyThreshold s) T u₀ u₁ u f g ∧
      (∃ r > 0, Throughout (GevreyData s r) T u₀ u₁ u f g) ∧ GevreyRates s T u :=
  realization.power_log.gevrey s hs

/-- The number of logarithms in the comparison is exactly the depth plus one. -/
theorem iterated_string (n : ℕ) (q : ℝ) (hq : 1 < q) :
    ∃ T u₀ u₁ u f g, Outcome (iterWeight q n) T u₀ u₁ u f g ∧
      IteratedRates q n T u :=
  square_realization.iter n hq

/-- The double logarithm with the specified shifts on all integer frequencies. -/
theorem double_string (q : ℝ) (hq : 1 < q) :
    ∃ T u₀ u₁ u f g, Outcome (doubleWeight q) T u₀ u₁ u f g ∧
      IteratedRates q 1 T u :=
  square_realization.double hq

#print axioms square_realization
#print axioms general_string
#print axioms natural_string
#print axioms iterated_string
#print axioms double_string
#print axioms realization_with_trace
#print axioms realization
#print axioms power_log_string
#print axioms gevrey_string
#print axioms necessary_rates
#print axioms Necessary.growth
#print axioms Necessary.positive_limsup

end Kirchhoff.Sharp
