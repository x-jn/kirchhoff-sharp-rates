module

public import Kirchhoff.Sharp.InverseBandTail

@[expose] public section

/-!
# Simultaneous sharpness of the sampled inverse and adjusted clock

At the actual mass and at the cutoff selected by the integral, the
necessary adjusted tail has exactly the order of remaining physical
time. All comparisons use the same solution and physical bands.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary Gevrey MeasureTheory
open scoped Topology

variable {a K z T : ℝ} {L : Shift} {φ X : ℝ → ℝ}
  {d : ℕ → ℝ} {i : ℝ → ℕ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

theorem Bands.sampled_clock_at_scale (h : Bands a L.w T u d i) (ha : 1 < a)
    (hg : 1 < a * L.d) (hw : Window a L φ) (hK : 0 ≤ K) (hT : 0 < T)
    (hx : Comparable (𝓝[<] T) X (M u)) :
    (∀ᶠ t in 𝓝[<] T, IntegrableOn (fun y => costEnvelope φ K y / y^3) (Ioi (X t))) ∧
      Comparable (𝓝[<] T) (fun t => T-t) (fun t => costTail (costEnvelope φ K) (X t)) := by
  obtain ⟨V,hV,U,hU,hX⟩ := hx.trans (h.mass ha hT)
  have ht := tendsto_atTop_mono' _ (hX.mono fun _ h' => h'.1)
    ((h.frequency ha).const_mul_atTop hV)
  have hp := hw.lowerWeight_pos ha hg.le one_pos
  have hm := (hw.lowerWeight_mono ha hg.le).mono (Ici_subset_Ioi.mpr one_pos)
  obtain ⟨c,hc,C,hC,hb⟩ := (hw.minorant ha hg.le).tail_bounds ha hp hm hV hU
  obtain ⟨hi,hadj⟩ := hw.adjusted_sampled_tail ha hg hK
  have hf : Comparable (𝓝[<] T) (fun t => continuousTail (lowerWeight φ) (X t))
      (fun t => tail L.w (i t)) := by
    refine ⟨c,hc,C,hC,?_⟩
    filter_upwards [hX, ht.eventually (eventually_ge_atTop 1)] with t h₁ h₂
    exact (hb _ _ h₂ h₁.1 h₁.2).2
  exact ⟨ht.eventually hi,((h.remaining hT).trans hf.symm).trans (hadj.comp ht).symm⟩

theorem Bands.sampled_matching (h : Bands a L.w T u d i) (ha : 1 < a)
    (hg : 1 < a * L.d) (hw : Window a L φ)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (hz : 0 < z) (hK : 0 ≤ K) :
    let G := costEnvelope φ K
    let N := fun t => costInverse G 0 (I T u (T-t) / z)
    Comparable (𝓝[<] T) (fun t => I T u (T-t)) (fun t => M u t * φ (M u t)) ∧
    Comparable (𝓝[<] T) (M u) N ∧
    (∀ σ > 0, Comparable (𝓝[<] T) (Z σ u) (fun t => (N t)^(4*σ))) ∧
    Comparable (𝓝[<] T) (fun t => T-t) (fun t => costTail G (M u t)) ∧
    Comparable (𝓝[<] T) (fun t => T-t) (fun t => costTail G (N t)) := by
  obtain ⟨hN,hZ⟩ := h.inverse_sampled_cost ha hg hw hu hT hz hK
  exact ⟨h.integral_cost ha hg.le hw hu hT,hN,hZ,
    (h.sampled_clock_at_scale ha hg hw hK hT (Comparable.refl _)).2,
    (h.sampled_clock_at_scale ha hg hw hK hT hN.symm).2⟩

#print axioms Bands.sampled_clock_at_scale
#print axioms Bands.sampled_matching

end Kirchhoff.Sharp
