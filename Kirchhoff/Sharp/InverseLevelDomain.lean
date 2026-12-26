module

public import Kirchhoff.Sharp.InverseLevel

@[expose] public section

/-!
# The domain of the positive-part passage integral

The sufficient lower threshold for the level is the value at frequency
one. No split at the generalized inverse is required for this fact.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary Gevrey MeasureTheory
open scoped Topology

variable {a K z B : ℝ} {L : Shift} {φ : ℝ → ℝ}

theorem Window.sampled_level_integrable (hw : Window a L φ) (ha : 1 < a)
    (hg : 1 < a * L.d) (hK : 0 ≤ K) (hz : 0 < z) (hB : z * costEnvelope φ K 1 ≤ B) :
    IntegrableOn (fun v => max (z*costEnvelope φ K v-B) 0 / v^3) (Ioi 0) := by
  let G := costEnvelope φ K
  have hm : Monotone G := costEnvelope_mono φ hK
  obtain ⟨y,hy,hi⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (hw.adjusted_sampled_tail ha hg hK).1).exists
  have hj : IntegrableOn (fun v => G v / v^3) (Ioi 1) := by
    have h₁ : IntegrableOn G (Icc 1 y) :=
      (hm.monotoneOn (Icc 1 y)).integrableOn_isCompact isCompact_Icc
    have h₂ : ContinuousOn (fun v : ℝ => (v^3)⁻¹) (Icc 1 y) :=
      (continuousOn_id.pow 3).inv₀ (fun _ hv => (pow_pos (one_pos.trans_le hv.1) _).ne')
    rw [← Ioc_union_Ioi_eq_Ioi hy]
    exact ((h₁.mul_continuousOn h₂ isCompact_Icc).mono_set Ioc_subset_Icc_self).union hi
  have hM : Measurable (fun v => max (z*G v-B) 0 / v^3) :=
    (((measurable_const.mul hm.measurable).sub measurable_const).max measurable_const).div
      (measurable_id.pow_const 3)
  apply (levelTail_at_cost hm hz one_pos hj).1.mono' hM.aestronglyMeasurable
  apply ae_restrict_of_forall_mem measurableSet_Ioi
  intro v hv
  have hv' := pow_nonneg hv.le 3
  change ‖max (z*G v-B) 0 / v^3‖ ≤ max (z*G v-z*G 1) 0 / v^3
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (le_max_right _ _) hv')]
  exact div_le_div_of_nonneg_right (max_le_max (sub_le_sub_left hB _) le_rfl) hv'

#print axioms Window.sampled_level_integrable

end Kirchhoff.Sharp
