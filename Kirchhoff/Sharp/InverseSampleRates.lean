module

public import Kirchhoff.Numerals
public import Kirchhoff.Sharp.InverseSampleNecessary
public import Kirchhoff.Sharp.InverseLevel

@[expose] public section

/-!
# Matching the accumulated level, moment and passage estimates

The current mass, every positive moment and the integral all refer to
one trajectory. The estimates hold for every fixed multiplier and
every logarithmic floor of the sampled weight.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary Gevrey MeasureTheory
open scoped Topology

variable {a T : ℝ} {L : Shift} {φ ψ : ℝ → ℝ}
  {d : ℕ → ℝ} {i : ℝ → ℕ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

section
attribute [local instance] Kirchhoff.numeralFour

def SampledRates (φ : ℝ → ℝ) (T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  Tendsto (M u) (𝓝[<] T) atTop ∧
  Comparable (𝓝[>] (0:ℝ)) (I T u) (fun h => M u (T-h) * φ (M u (T-h))) ∧
  ∀ K ≥ 0, ∀ z > 0,
    let G := costEnvelope φ K
    let N := fun t => costInverse G 0 (I T u (T-t)/z)
    Tendsto N (𝓝[<] T) atTop ∧
    Comparable (𝓝[<] T) (M u) N ∧
    (∀ σ > 0, Comparable (𝓝[<] T) (Z σ u) (fun t => (N t)^(4*σ))) ∧
    Comparable (𝓝[<] T) (fun t => T-t) (fun t => costTail G (M u t)) ∧
    Comparable (𝓝[<] T) (fun t => T-t) (fun t => costTail G (N t)) ∧
    (∀ᶠ t in 𝓝[<] T, IntegrableOn (fun v => max (z*G v-I T u (T-t)) 0 / v^3) (Ioi 0)) ∧
    Comparable (𝓝[<] T) (fun t => T-t) (fun t => levelTail G z (I T u (T-t)))

end

theorem Bands.sampled_rates_of_eq (h : Bands a L.w T u d i) (ha : 1 < a)
    (hg : 1 < a * L.d) (hw : Window a L ψ) (he : ∀ x ≥ 1, ψ x = φ x)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) : SampledRates φ T u := by
  have hm := h.mass_limit ha hT
  refine ⟨hm,?_,?_⟩
  · apply (h.remaining_cost ha hg.le hw hu hT).congr EventuallyEq.rfl
    apply Flow.remaining_eventually (T := T)
      (P := fun _ t => M u t * ψ (M u t) = M u t * φ (M u t))
    filter_upwards [hm.eventually (eventually_ge_atTop 1)] with t h₁
    rw [he _ h₁]
  intro K hK z hz
  rw [← costEnvelope_eq_on_physical he K]
  let N := fun t => costInverse (costEnvelope ψ K) 0 (I T u (T-t)/z)
  obtain ⟨_,hN,hZ,hM,hN'⟩ := h.sampled_matching ha hg hw hu hT hz hK
  obtain ⟨c,hc,_,_,hl⟩ := hN.symm
  have ht : Tendsto N (𝓝[<] T) atTop := tendsto_atTop_mono' _ (hl.mono fun _ h₁ => h₁.1)
    (hm.const_mul_atTop hc)
  obtain ⟨hi,hlev⟩ := hw.sampled_level_tail (Y := fun t => I T u (T-t)) ha hg hK hz ht
  exact ⟨ht,hN,hZ,hM,hN',hi,hN'.trans hlev.symm⟩

theorem Bands.sampled_rates (h : Bands a L.w T u d i) (ha : 1 < a)
    (hg : 1 < a * L.d) (hw : Window a L φ)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) : SampledRates φ T u :=
  h.sampled_rates_of_eq ha hg hw (fun _ _ => rfl) hu hT

#print axioms Bands.sampled_rates_of_eq
#print axioms Bands.sampled_rates

end Kirchhoff.Sharp
