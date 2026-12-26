module

public import Kirchhoff.Sharp.Core
public import Kirchhoff.Sharp.DilationCapMoment
public import Kirchhoff.Sharp.DilationOscillation

@[expose] public section

/-!
# Physical realization under a scalar dilation hypothesis

The solution has the ordinary inverse-tail rate at all positive orders.
The necessary bounds for arbitrary solutions apply to the same weight
and require only its upper dilation inequality.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Set Filter Necessary
open scoped Topology

variable {φ : ℝ → ℝ} {b p D X q : ℝ}

/-- A single physical wave for the entire inverse-clock scale. -/
theorem dilation_string (hb : 1 < b) (hp : 1 < p) (hD : D < b)
    (hX : 0 < X) (hφ : 0 < φ X) (hm : MonotoneOn φ (Ici X))
    (hr : ∀ x ≥ X, p * φ x ≤ φ (b*x) ∧ φ (b*x) ≤ D * φ x) :
    ∃ T u₀ u₁ u f g, Outcome φ T u₀ u₁ u f g ∧
      Dilation.Rates φ T u ∧ Dilation.ExactRates φ X T u := by
  have hpD := le_of_mul_le_mul_right ((hr X le_rfl).1.trans (hr X le_rfl).2) hφ
  have H : Dilation.Upper φ b D X :=
    ⟨hb,(zero_lt_one.trans hp).trans_le hpD,hD,hX,hφ,hm,fun x hx => (hr x hx).2⟩
  obtain ⟨T,u₀,u₁,u,f,g,ho,hs⟩ := realization.dilation hb hp hD hX hφ hm hr
  exact ⟨T,u₀,u₁,u,f,g,ho,hs,hs.exact_rates H⟩

/-- A limit at a single dilation suffices. -/
theorem ratio_limit_string (hq : 1 < q) (hq' : q < b)
    (hX : 0 < X) (hφ : 0 < φ X) (hm : MonotoneOn φ (Ici X))
    (ht : Tendsto (fun x => φ (b*x) / φ x) atTop (𝓝 q)) :
    ∃ T u₀ u₁ u f g, Outcome φ T u₀ u₁ u f g ∧
      Dilation.Rates φ T u ∧ ∃ Y > 0, Dilation.ExactRates φ Y T u := by
  obtain ⟨p,D,Y,hp,hD,hY,hy,hm',hr⟩ := Dilation.of_ratio_limit hq hq' hX hφ hm ht
  obtain ⟨T,u₀,u₁,u,f,g,ho,hs,he⟩ :=
    dilation_string (hq.trans hq') hp hD hY hy hm' hr
  exact ⟨T,u₀,u₁,u,f,g,ho,hs,Y,hY,he⟩

/-- Successive ratios may vary arbitrarily in the given interval. -/
theorem stairs_string (hb : 1 < b) (hp : 1 < p) (hD : D < b)
    {r : ℕ → ℝ} (hr : ∀ j, p ≤ r j ∧ r j ≤ D) :
    ∃ T u₀ u₁ u f g, Outcome (Dilation.stairs b r) T u₀ u₁ u f g ∧
      Dilation.Rates (Dilation.stairs b r) T u ∧
      Dilation.ExactRates (Dilation.stairs b r) 1 T u := by
  obtain ⟨hm,hs⟩ := Dilation.stairs_criterion hb hp hr
  exact dilation_string hb hp hD zero_lt_one (by rw [Dilation.stairs_one]; exact zero_lt_one) hm hs

/-- One explicit family cannot be compared, even up to multiplicative
constants, to any weight with a limiting ratio at the chosen dilation. -/
theorem alternating_string (hp : 1 < p) (hpD : p < D) (hD : D < b) :
    let φ := Dilation.stairs b (Dilation.alternating p D)
    (∀ (ψ : ℝ → ℝ) (q : ℝ), Tendsto (fun x => ψ (b*x) / ψ x) atTop (𝓝 q) →
      ¬Comparable atTop ψ φ) ∧
    ∃ T u₀ u₁ u f g, Outcome φ T u₀ u₁ u f g ∧
      Dilation.Rates φ T u ∧ Dilation.ExactRates φ 1 T u := by
  have hb := (hp.trans hpD).trans hD
  exact ⟨fun _ _ ht => Dilation.not_comparable hb hp hpD ht,
    stairs_string hb hp hD (Dilation.alternating_mem hpD.le)⟩

#print axioms dilation_string
#print axioms ratio_limit_string
#print axioms stairs_string
#print axioms alternating_string
#print axioms Dilation.Upper.necessary_exact

end Kirchhoff.Sharp
