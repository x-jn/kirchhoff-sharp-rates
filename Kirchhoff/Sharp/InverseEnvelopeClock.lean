module

public import Kirchhoff.Sharp.InverseEnvelope
public import Kirchhoff.Sharp.AsymptoticBands

@[expose] public section

/-!
# Clocks for spectral weights with no monotonicity assumption

The monotone minorant defines a canonical tail integral. The data
spaces for the minorant and the original weight agree up to a
constant change of positive radius. At the same radius the transfer
from the original weight to its minorant preserves the peak constant.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter MeasureTheory Necessary Gevrey
open scoped Topology

variable {a T r : ℝ} {L : Shift} {φ : ℝ → ℝ} {d : ℕ → ℝ}
  {u : ℝ → ℝ → ℝ} {i : ℝ → ℕ} {u₀ u₁ : ℝ → ℝ}

theorem Data.minorant (hw : Data φ r u₀ u₁) (hr : 0 ≤ r)
    (hW : Window a L φ) (ha : 1 < a) (hg : 1 ≤ a*L.d) :
    Data (lowerWeight φ) r u₀ u₁ := by
  apply hw.of_eventually_le
  exact Eventually.of_forall fun _ => mul_le_mul_of_nonneg_left
    (hW.lowerWeight_le ha hg (by unfold freq; positivity)) hr

theorem Window.data_minorant_iff (hW : Window a L φ) (ha : 1 < a) (hg : 1 ≤ a*L.d) :
    (∃ r > 0, Data φ r u₀ u₁) ↔ ∃ r > 0, Data (lowerWeight φ) r u₀ u₁ := by
  constructor
  · rintro ⟨r,hr,hw⟩
    exact ⟨r,hr,hw.minorant hr.le hW ha hg⟩
  rintro ⟨r,hr,hw⟩
  obtain ⟨C,hC,he⟩ := hW.lowerWeight_compare ha hg
  refine ⟨r/C,div_pos hr hC,hw.of_eventually_le (Eventually.of_forall fun n => ?_)⟩
  have hn : 1 ≤ freq n := le_add_of_nonneg_left (Nat.cast_nonneg _)
  calc
    _ ≤ (r/C)*(C * lowerWeight φ (freq n)) :=
      mul_le_mul_of_nonneg_left (he _ hn).2.2 (div_pos hr hC).le
    _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ hC.ne']

theorem Window.minorant_peaks (hW : Window a L φ) (ha : 1 < a) (hg : 1 ≤ a*L.d)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (hr : 0 < r)
    (hw : Data φ r u₀ u₁) (hb : unbounded T u)
    {c : ℝ} (hc : 0 < c) (hc₁ : c * (doubledEnergy u 0 + 1) < r)
    (hc₂ : 2*c < r) (B : ℝ) :
    ∃ᶠ h in 𝓝[>] (0:ℝ), h < T ∧ B < M u (T-h) ∧
      IntegrableOn (fun y => lowerWeight φ y / y^2) (Ioi (M u (T-h))) ∧
      0 < continuousTail (lowerWeight φ) (M u (T-h)) ∧
      c * continuousTail (lowerWeight φ) (M u (T-h)) < h :=
  continuous_peaks hu hT hr (hw.minorant hr.le hW ha hg) hb
    (hW.lowerWeight_pos ha hg one_pos)
    ((hW.lowerWeight_mono ha hg).mono (Ici_subset_Ioi.mpr one_pos)) hc hc₁ hc₂ B

theorem Bands.minorant_clock (hb : Bands a L.w T u d i) (ha : 1 < a) (hT : 0 < T)
    (hW : Window a L φ) (hg : 1 ≤ a*L.d) :
    Tendsto (M u) (𝓝[<] T) atTop ∧
    (∀ᶠ t in 𝓝[<] T, IntegrableOn (fun y => lowerWeight φ y / y^2) (Ioi (M u t)) ∧
      0 < continuousTail (lowerWeight φ) (M u t)) ∧
    Comparable (𝓝[<] T) (fun t => T-t) (fun t => continuousTail (lowerWeight φ) (M u t)) :=
  hb.continuous_clock ha hT (hW.minorant ha hg) (hW.lowerWeight_pos ha hg one_pos)
    ((hW.lowerWeight_mono ha hg).mono (Ici_subset_Ioi.mpr one_pos))

/-- The conclusion bounds the radius of the original spectral weight. -/
theorem Bands.minorant_radius (hb : Bands a L.w T u d i) (ha : 1 < a) (hT : 0 < T)
    (hW : Window a L φ) (hg : 1 ≤ a*L.d)
    (hu : SmoothSolution u T u₀ u₁) :
    IsLUB (radii φ u₀ u₁) (radius φ u₀ u₁) ∧
    ∃ C > 0, (∀ᶠ t in 𝓝[<] T, T-t ≤ C * continuousTail (lowerWeight φ) (M u t)) ∧
      radius φ u₀ u₁ ≤ C * max (doubledEnergy u 0 + 1) 2 ∧
      ∀ t ∈ Ico 0 T, radius φ (u t) (velocity u t) ≤ C * max (doubledEnergy u 0 + 1) 2 := by
  obtain ⟨hψ,C,hC,he,hbound,_⟩ := hb.finite_radius ha hT (hW.minorant ha hg)
    (hW.lowerWeight_pos ha hg one_pos)
    ((hW.lowerWeight_mono ha hg).mono (Ici_subset_Ioi.mpr one_pos)) hu
  have hupper : C * max (doubledEnergy u 0 + 1) 2 ∈ upperBounds (radii φ u₀ u₁) :=
    fun _ hw => (hψ.1 ⟨hw.1,hw.2.minorant hw.1 hW ha hg⟩).trans hbound
  have h₀ : Data φ 0 (u 0) (velocity u 0) := by
    have hs := ((valid hu hT).energy 0 ⟨le_rfl,hT⟩).summable
    simpa only [Data, Flow.e, Flow.physical, mul_zero, zero_mul, exp_zero, one_mul,
      add_comm (coeff (velocity u 0) _ ^ 2)] using hs
  have hne : (radii φ u₀ u₁).Nonempty :=
    ⟨0, le_rfl, (data_iff_initial hu ⟨le_rfl,hT⟩ φ 0).mp h₀⟩
  have hlub : IsLUB (radii φ u₀ u₁) (radius φ u₀ u₁) :=
    isLUB_csSup hne ⟨_,hupper⟩
  refine ⟨hlub, C, hC, he, hlub.2 hupper, fun t ht => ?_⟩
  rw [radius_eq_initial hu ht φ]
  exact hlub.2 hupper

#print axioms Window.data_minorant_iff
#print axioms Window.minorant_peaks
#print axioms Bands.minorant_clock
#print axioms Bands.minorant_radius

end Kirchhoff.Sharp
