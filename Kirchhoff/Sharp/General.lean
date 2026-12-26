module

public import Kirchhoff.Sharp.Reduction
public import Kirchhoff.Sharp.Sampling
public import Kirchhoff.Sharp.AsymptoticBands
public import Kirchhoff.Sharp.Dilation

@[expose] public section
noncomputable section
namespace Kirchhoff.Sharp

open Set Filter Gevrey Necessary MeasureTheory
open scoped Topology

variable {a T : ℝ} {φ ψ : ℝ → ℝ} {L : Shift} {d : ℕ → ℝ} {i : ℝ → ℕ}
  {u₀ u₁ f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}

/-- Discrete and continuous versions of the same physical clock. -/
def Correspondence (a : ℝ) (φ : ℝ → ℝ) (T : ℝ) (u : ℝ → ℝ → ℝ)
    (d : ℕ → ℝ) (i : ℝ → ℕ) : Prop :=
  (∀ R > 0, Summable (grid a R φ) ∧ Bands a (grid a R φ) T u d i) ∧
  Tendsto (M u) (𝓝[<] T) atTop ∧
  ∀ x₀ : ℝ, 0 < φ x₀ → MonotoneOn φ (Ici x₀) →
  (∀ᶠ t in 𝓝[<] T, IntegrableOn (fun y => φ y / y^2) (Ioi (M u t)) ∧
      0 < continuousTail φ (M u t)) ∧
  Comparable (𝓝[<] T) (fun t => T-t) (fun t => continuousTail φ (M u t))

theorem Bands.correspondence (h : Bands a L.w T u d i) (ha : 1 < a) (hT : 0 < T)
    (hW : Window a L φ) : Correspondence a φ T u d i :=
  ⟨fun _ hR => h.sample hW ha hR, h.mass_limit ha hT,
    fun _ hp hm => (h.continuous_clock ha hT hW hp hm).2⟩

theorem Realization.general (H : Realization) :
    ∃ a : ℝ, 1 < a ∧ a < 18/5 ∧ ∀ φ : ℝ → ℝ,
      (∃ L : Shift, L.Good a ∧ Window a L φ) →
      ∃ T u₀ u₁ u f g d i, Outcome φ T u₀ u₁ u f g ∧ Correspondence a φ T u d i := by
  obtain ⟨a,ha,hu,h⟩ := H
  refine ⟨a,ha,hu,?_⟩
  rintro φ ⟨L,hL,hW⟩
  obtain ⟨T,u₀,u₁,u,f,g,d,i,ho,hb⟩ := h L hL φ hW
  exact ⟨T,u₀,u₁,u,f,g,d,i,ho,hb.correspondence ha ho.breakdown.positive hW⟩

theorem Outcome.congr (h : Outcome φ T u₀ u₁ u f g)
    (he : ∀ᶠ n : ℕ in atTop, φ (freq n) = ψ (freq n)) :
    Outcome ψ T u₀ u₁ u f g := by
  refine { h with thresholds := ?_ }
  obtain ⟨r,R,hr,hR,ht⟩ := h.thresholds
  exact ⟨r,R,hr,hR,ht.imp fun _ _ hs => (threshold_iff_of_eventuallyEq he).mp hs⟩

#print axioms Realization.general
#print axioms Outcome.congr

end Kirchhoff.Sharp
