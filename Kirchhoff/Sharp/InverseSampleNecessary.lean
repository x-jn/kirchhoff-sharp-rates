module

public import Kirchhoff.Numerals
public import Kirchhoff.Sharp.InverseLevel
public import Kirchhoff.Sharp.NecessaryDefectRates

@[expose] public section

/-!
# The universal estimates matched by the band construction

All input hypotheses on the weight are scalar. The clock and inverse
use the unmodified physical samples. The comparison with the monotone
minorant needs no measurability of the original real weight.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary Gevrey MeasureTheory
open scoped Topology

variable {a K : ℝ} {L : Shift} {φ ψ : ℝ → ℝ}

theorem costEnvelope_eq_on_physical (he : ∀ x ≥ 1, ψ x = φ x) (K : ℝ) :
    costEnvelope ψ K = costEnvelope φ K := by
  have hn (n : ℕ) : ψ (freq n) = φ (freq n) := he _ (le_add_of_nonneg_left (Nat.cast_nonneg n))
  funext x
  simp only [costEnvelope,flooredWeight,hn]

theorem minorant_tail_eq_on_physical (he : ∀ x ≥ 1, ψ x = φ x) :
    continuousTail (lowerWeight ψ) =ᶠ[atTop] continuousTail (lowerWeight φ) := by
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  have he' : EqOn ψ φ (Ici y) := fun z hz => he z ((hx.trans hy.le).trans hz)
  simp only [lowerWeight,he'.image_eq]

section
attribute [local instance] Kirchhoff.numeralTwo Kirchhoff.numeralFour

/-- The cutoff controls the integrated level and the mass together.
The lower-tail constant is uniform over the data, radius and multiplier. -/
def SampledNecessity (φ : ℝ → ℝ) : Prop :=
  ∀ K ≥ 0, let G := costEnvelope φ K
    Comparable atTop (costTail G) (continuousTail (lowerWeight φ)) ∧
    ∃ c > 0, ∀ {T r z : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ},
      SmoothSolution u T u₀ u₁ → 0 < T → Data φ r u₀ u₁ → unbounded T u → 0 < z → z < 4*r →
      let N := fun h => costInverse G 0 (I T u h/z)
      InverseClock G 0 z (doubledEnergy u 0) T u ∧
      Comparable (𝓝[>] (0:ℝ)) (I T u) (fun h => N h * φ (N h)) ∧
      (∀ᶠ h in 𝓝[>] (0:ℝ), 0 < costTail G (N h) ∧
        c * costTail G (N h) ≤ costTail G (2*N h) ∧
        IntegrableOn (fun v => max (z*G v-I T u h) 0 / v^3) (Ioi 0) ∧
        z * costTail G (2*N h) ≤ levelTail G z (I T u h) ∧
        levelTail G z (I T u h) ≤ z * costTail G (1/2 * N h) ∧
        levelTail G z (I T u h) ≤ doubledEnergy u 0 * h) ∧
      ∀ P Q, TracePair T u P Q → ∀ D > energyDefect u P Q,
        ∀ᶠ h in 𝓝[>] (0:ℝ), M u (T-h)^2 ≤ D * N h ^ 2 ∧
          0 < c*z * costTail G (N h) ∧
          c*z * costTail G (N h) ≤ levelTail G z (I T u h) ∧ levelTail G z (I T u h) ≤ D*h

end

theorem Window.sampled_necessary_of_eq (hw : Window a L ψ) (ha : 1 < a)
    (hg : 1 < a * L.d) (he : ∀ x ≥ 1, ψ x = φ x) : SampledNecessity φ := by
  intro K hK G
  have eqG := costEnvelope_eq_on_physical he K
  have htail := (hw.adjusted_sampled_tail ha hg hK).2
  have hctrl := hw.sampled_tail_control ha hg hK
  rw [eqG] at htail hctrl
  obtain ⟨c,hc,hcmp⟩ := hctrl
  refine ⟨htail.congr EventuallyEq.rfl (minorant_tail_eq_on_physical he),c,hc,?_⟩
  intro T r z u u₀ u₁ hu hT hd hb hz hz' N
  have hclock := generalized_envelope_clock hu hT hd hb hK hz hz'
  have ht : Tendsto N (𝓝[>] (0:ℝ)) atTop := hclock.1
  have hi : Comparable (𝓝[>] (0:ℝ)) (I T u) (fun h => N h * φ (N h)) := by
    have ht' : Tendsto (fun h => costInverse (costEnvelope ψ K) 0 (I T u h/z))
        (𝓝[>] (0:ℝ)) atTop := by rw [eqG]; exact ht
    have h := hw.sampled_inverse_level ha hg hK hz ht'
    rw [eqG] at h
    apply h.congr EventuallyEq.rfl
    filter_upwards [ht.eventually (eventually_ge_atTop 1)] with t ht₀
    exact congrArg (N t * ·) (he _ ht₀)
  have hG := costEnvelope_tendsto φ hK
  have hm := (costEnvelope_mono φ hK).monotoneOn (Ici 0)
  have hs : ∀ᶠ x in atTop, ∀ n, x ≤ freq n → G x ≤ freq n * flooredWeight φ K (freq n) :=
    Eventually.of_forall fun _ _ hn => costEnvelope_le φ hK hn
  have hd' := hd.floor hu hT K
  have he₀ := continuous_cost hu hT hd' hb hG hm hs hz hz'
  have h₂ := hcmp hz he₀ ht
  have hf := (hw.adjusted_sampled_tail ha hg hK).1
  rw [eqG] at hf
  have h₃ : ∀ᶠ h in 𝓝[>] (0:ℝ),
      IntegrableOn (fun v => max (z*G v-I T u h) 0 / v^3) (Ioi 0) ∧
      z * costTail G (2*N h) ≤ levelTail G z (I T u h) ∧
      levelTail G z (I T u h) ≤ z * costTail G (1/2 * N h) := by
    filter_upwards [ht.eventually (eventually_gt_atTop 0),
      (ht.const_mul_atTop (show (0:ℝ) < 1/2 by norm_num)).eventually hf] with h h₀ hhi
    exact levelTail_bracket hG (costEnvelope_mono φ hK) hz h₀ hhi
  refine ⟨hclock,hi,?_,?_⟩
  · filter_upwards [h₂,h₃,envelope_clock hu hT hd hb hK hz hz'] with h h₄ h₅ h₆
    exact ⟨h₄.1,h₄.2.1,h₅.1,h₅.2.1,h₅.2.2,h₆.2⟩
  intro P Q hp D hD
  have hpos := hp.defect_nonneg.trans_lt hD
  have hbudget := hp.budget hu hT hD
  have hm' := (hbudget.generalized_clock hpos hu hT hd' hb hG hm hs hz hz').2
  have hc' := hbudget.positive_clock hpos hu hT hd' hb hm hs hz hz'
  filter_upwards [hm',h₂,h₃,hc'] with h h₄ h₅ h₆ h₇
  refine ⟨h₄.2.1,mul_pos (mul_pos hc hz) h₅.1,?_,h₇.2⟩
  rw [mul_comm c z,mul_assoc]
  exact (mul_le_mul_of_nonneg_left h₅.2.1 hz.le).trans h₆.2.1

theorem Window.sampled_necessary (hw : Window a L φ) (ha : 1 < a)
    (hg : 1 < a * L.d) : SampledNecessity φ :=
  hw.sampled_necessary_of_eq ha hg (fun _ _ => rfl)

#print axioms costEnvelope_eq_on_physical
#print axioms minorant_tail_eq_on_physical
#print axioms Window.sampled_necessary_of_eq
#print axioms Window.sampled_necessary

end Kirchhoff.Sharp
