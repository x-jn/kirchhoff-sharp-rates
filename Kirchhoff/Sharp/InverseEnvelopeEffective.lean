module

public import Kirchhoff.Sharp.InverseEnvelopeIntegral
public import Kirchhoff.Sharp.AsymptoticEffective

@[expose] public section

/-!
# Quantified peaks and a radius test for the monotone minorant

The same initial radius is available after passing to the minorant.
The loss for a measurable oscillatory weight is the pointwise
comparison constant of its minorant on the physical frequency axis.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter MeasureTheory Necessary Gevrey
open scoped Topology

variable {a T r c : ℝ} {L : Shift} {φ : ℝ → ℝ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

theorem Window.minorant_effective_peaks (hW : Window a L φ) (ha : 1 < a) (hg : 1 ≤ a*L.d)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (hr : 0 < r)
    (hw : Data φ r u₀ u₁) (hb : unbounded T u)
    (hc : 0 < c) (hc' : c * max (doubledEnergy u 0) 1 < 4*r) (B : ℝ) :
    ∃ᶠ h in 𝓝[>] (0:ℝ), h < T ∧ B < M u (T-h) ∧
      0 < continuousTail (lowerWeight φ) (M u (T-h)) ∧
      c * continuousTail (lowerWeight φ) (M u (T-h)) < h := by
  have hp := hW.lowerWeight_pos ha hg one_pos
  have hm := (hW.lowerWeight_mono ha hg).mono (Ici_subset_Ioi.mpr one_pos)
  have hc₁ := (mul_le_mul_of_nonneg_left (le_max_left _ _) hc.le).trans_lt hc'
  have hc₂ : c * (1:ℝ)^2 < 4*r := by
    rw [one_pow]
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) hc.le).trans_lt hc'
  have hh := effectiveTail_peaks hu hT (hw.minorant hr.le hW ha hg) hb hp hm hc hc₁
    one_pos hc₂ (max B 1)
  simp only [div_one] at hh
  apply hh.mono
  rintro h ⟨ht,hM,hi,hp',hs⟩
  obtain ⟨hB,hM'⟩ := max_lt_iff.mp hM
  have h₀ := continuousTail_lower hp hm (one_pos.trans hM') hM'.le hi
  refine ⟨ht,hB,hp',lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hc.le) hs⟩
  linarith only [h₀]

theorem Window.minorant_radius_bound (hW : Window a L φ) (ha : 1 < a) (hg : 1 ≤ a*L.d)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (hr : 0 < r)
    (hw : Data φ r u₀ u₁) (hb : unbounded T u)
    {C : ℝ} (hC : 0 < C)
    (hclock : ∀ᶠ h in 𝓝[>] (0:ℝ), h ≤ C * continuousTail (lowerWeight φ) (M u (T-h))) :
    4*r ≤ C * max (doubledEnergy u 0) √(doubledEnergy u 0) :=
  effective_radius_bound hu hT (hw.minorant hr.le hW ha hg) hb
    (hW.lowerWeight_pos ha hg one_pos)
    ((hW.lowerWeight_mono ha hg).mono (Ici_subset_Ioi.mpr one_pos)) hC hclock

theorem Window.measurable_effective_peaks (hW : Window a L φ) (ha : 1 < a) (hg : 1 ≤ a*L.d)
    (hm : Measurable φ) :
    ∃ K > 0, ∀ {T r : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ},
      SmoothSolution u T u₀ u₁ → 0 < T → 0 < r → Data φ r u₀ u₁ → unbounded T u →
      ∀ c > 0, c * max (doubledEnergy u 0) 1 < 4*r → ∀ B : ℝ,
      ∃ᶠ h in 𝓝[>] (0:ℝ), h < T ∧ B < M u (T-h) ∧
        0 < continuousTail φ (M u (T-h)) ∧ c/K * continuousTail φ (M u (T-h)) < h := by
  obtain ⟨K,hK,hi⟩ := hW.integral_minorant ha hg hm
  refine ⟨K,hK,?_⟩
  intro T r u u₀ u₁ hu hT hr hw hb c hc hc' B
  apply (hW.minorant_effective_peaks ha hg hu hT hr hw hb hc hc' (max B 1)).mono
  rintro h ⟨hh,hx,_,hy⟩
  obtain ⟨hx₁,hx₂⟩ := max_lt_iff.mp hx
  obtain ⟨_,hj₁,hj₂,hj₃⟩ := hi _ hx₂.le
  refine ⟨hh,hx₁,hj₁.trans_le hj₂,?_⟩
  apply (mul_le_mul_of_nonneg_left hj₃ (div_pos hc hK).le).trans_lt
  rw [← mul_assoc, div_mul_cancel₀ _ hK.ne']
  exact hy

#print axioms Window.minorant_effective_peaks
#print axioms Window.minorant_radius_bound
#print axioms Window.measurable_effective_peaks

end Kirchhoff.Sharp
