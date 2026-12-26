module

public import Kirchhoff.Sharp.InverseEnvelopeClock

@[expose] public section

/-!
# The tail of a measurable, possibly oscillatory spectral weight

On every admissible spectral window the genuine integral is equivalent
to the monotone minorant integral, with one constant for all large
cutoffs. This transfers both the universal peaks and the two-sided
clock on constructed bands.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter MeasureTheory Necessary Gevrey
open scoped Topology

variable {a T r : ℝ} {L : Shift} {φ : ℝ → ℝ} {d : ℕ → ℝ}
  {u : ℝ → ℝ → ℝ} {i : ℝ → ℕ} {u₀ u₁ : ℝ → ℝ}

theorem Window.integral_minorant (hW : Window a L φ) (ha : 1 < a) (hg : 1 ≤ a*L.d)
    (hm : Measurable φ) :
    ∃ C > 0, ∀ x ≥ 1, IntegrableOn (fun y => φ y / y^2) (Ioi x) ∧
      0 < continuousTail (lowerWeight φ) x ∧
      continuousTail (lowerWeight φ) x ≤ continuousTail φ x ∧
      continuousTail φ x ≤ C * continuousTail (lowerWeight φ) x := by
  obtain ⟨C,hC,hw⟩ := hW.lowerWeight_compare ha hg
  have hp := hW.lowerWeight_pos ha hg one_pos
  have hu := (hW.lowerWeight_mono ha hg).mono (Ici_subset_Ioi.mpr one_pos)
  obtain ⟨_,_,_,_,ht⟩ := (hW.minorant ha hg).tail_bounds ha hp hu one_pos one_pos
  have hi := (ht 0 1 le_rfl (by simp) (by simp)).1
  refine ⟨C,hC,fun x hx => ?_⟩
  obtain ⟨hj,hp',_⟩ := continuousTail_restrict hp hu one_pos le_rfl hx hi
  have hk : Integrable (fun y => C * (lowerWeight φ y / y^2)) (volume.restrict (Ioi x)) :=
    Integrable.const_mul hj C
  have hu' (y : ℝ) (hy : y ∈ Ioi x) : φ y / y^2 ≤ C * (lowerWeight φ y / y^2) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hw y (hx.trans hy.le)).2.2 (sq_nonneg y)
  have hl : IntegrableOn (fun y => φ y / y^2) (Ioi x) := by
    apply hk.mono' (hm.div (measurable_id.pow_const 2)).aestronglyMeasurable
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro y hy
    obtain ⟨hy₁,hy₂,_⟩ := hw y (hx.trans hy.le)
    change ‖φ y / y^2‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hy₁.le.trans hy₂) (sq_nonneg y))]
    exact hu' y hy
  refine ⟨hl,hp',setIntegral_mono_on hj hl measurableSet_Ioi (fun y hy =>
    div_le_div_of_nonneg_right (hw y (hx.trans hy.le)).2.1 (sq_nonneg y)), ?_⟩
  have hr := setIntegral_mono_on hl hk measurableSet_Ioi hu'
  rw [integral_const_mul] at hr
  exact hr

theorem Bands.measurable_clock (hb : Bands a L.w T u d i) (ha : 1 < a) (hT : 0 < T)
    (hW : Window a L φ) (hg : 1 ≤ a*L.d) (hm : Measurable φ) :
    Tendsto (M u) (𝓝[<] T) atTop ∧
    (∀ᶠ t in 𝓝[<] T, IntegrableOn (fun y => φ y / y^2) (Ioi (M u t)) ∧
      0 < continuousTail φ (M u t)) ∧
    Comparable (𝓝[<] T) (fun t => T-t) (fun t => continuousTail φ (M u t)) := by
  obtain ⟨C,hC,hw⟩ := hW.integral_minorant ha hg hm
  obtain ⟨ht,_,hc⟩ := hb.minorant_clock ha hT hW hg
  have he := (ht.eventually (eventually_ge_atTop 1)).mono fun t ht' => hw (M u t) ht'
  refine ⟨ht, he.mono fun _ h => ⟨h.1,h.2.1.trans_le h.2.2.1⟩,
    hc.trans (Comparable.symm ⟨1,one_pos,C,hC,?_⟩)⟩
  filter_upwards [he] with t ht'
  rw [one_mul]
  exact ht'.2.2

theorem Window.measurable_peaks (hW : Window a L φ) (ha : 1 < a) (hg : 1 ≤ a*L.d)
    (hm : Measurable φ) (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hr : 0 < r) (hw : Data φ r u₀ u₁) (hb : unbounded T u) :
    ∃ c > 0, ∀ B : ℝ, ∃ᶠ h in 𝓝[>] (0:ℝ), h < T ∧ B < M u (T-h) ∧
      IntegrableOn (fun y => φ y / y^2) (Ioi (M u (T-h))) ∧
      0 < continuousTail φ (M u (T-h)) ∧ c * continuousTail φ (M u (T-h)) < h := by
  obtain ⟨C,hC,hi⟩ := hW.integral_minorant ha hg hm
  let E := max (doubledEnergy u 0 + 1) 2
  have hE : 0 < E := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) (le_max_right _ _)
  obtain ⟨c,hc,hc'⟩ := exists_between (div_pos hr hE)
  have hc₀ := (lt_div_iff₀ hE).mp hc'
  have hc₁ := (mul_le_mul_of_nonneg_left (le_max_left (doubledEnergy u 0 + 1) 2) hc.le).trans_lt hc₀
  have hc₂ := (mul_le_mul_of_nonneg_left (le_max_right (doubledEnergy u 0 + 1) 2) hc.le).trans_lt hc₀
  rw [mul_comm] at hc₂
  refine ⟨c/C, div_pos hc hC, fun B => ?_⟩
  apply (hW.minorant_peaks ha hg hu hT hr hw hb hc hc₁ hc₂ (max B 1)).mono
  rintro h ⟨hh,hx,_,_,hy⟩
  obtain ⟨hx₁,hx₂⟩ := max_lt_iff.mp hx
  obtain ⟨hj,hj₁,hj₂,hj₃⟩ := hi _ hx₂.le
  refine ⟨hh,hx₁,hj,hj₁.trans_le hj₂,?_⟩
  apply (mul_le_mul_of_nonneg_left hj₃ (div_pos hc hC).le).trans_lt
  rw [← mul_assoc, div_mul_cancel₀ _ hC.ne']
  exact hy

#print axioms Window.integral_minorant
#print axioms Window.measurable_peaks
#print axioms Bands.measurable_clock

end Kirchhoff.Sharp
