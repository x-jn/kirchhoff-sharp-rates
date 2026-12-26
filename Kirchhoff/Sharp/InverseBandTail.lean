module

public import Kirchhoff.Sharp.InverseBandSample

@[expose] public section

/-!
# The adjusted clock of a sampled cost

For a monotone cost comparable to x φ(x), the endpoint correction
cannot cancel the integral at leading order. A dilation that at least
doubles the cost controls the correction by one clock decrement.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary Gevrey MeasureTheory
open scoped Topology

variable {G φ : ℝ → ℝ} {m C R x : ℝ}

private theorem integral_bounds (hg : Monotone G)
    (hp : 0 < φ 1) (hm : MonotoneOn φ (Ici 1))
    (hi : IntegrableOn (fun y => φ y / y^2) (Ioi 1))
    (hm₀ : 0 < m) (hx : 1 ≤ x)
    (he : ∀ y ≥ x, m * (y * φ y) ≤ G y ∧ G y ≤ C * (y * φ y)) :
    IntegrableOn (fun y => G y / y^3) (Ioi x) ∧
      m * continuousTail φ x ≤ ∫ y in Ioi x, G y / y^3 ∧
      (∫ y in Ioi x, G y / y^3) ≤ C * continuousTail φ x := by
  have hj : Integrable (fun y => φ y / y^2) (volume.restrict (Ioi x)) :=
    hi.mono_set (Ioi_subset_Ioi hx)
  have hc (y : ℝ) (hy : y ∈ Ioi x) :
      m * (φ y / y^2) ≤ G y / y^3 ∧ G y / y^3 ≤ C * (φ y / y^2) := by
    have h₀ := (one_pos.trans_le hx).trans hy
    have h₁ := (he y hy.le).1
    have h₂ := (he y hy.le).2
    constructor
    · exact le_trans (le_of_eq (by field_simp))
        (div_le_div_of_nonneg_right h₁ (pow_pos h₀ 3).le)
    · exact (div_le_div_of_nonneg_right h₂ (pow_pos h₀ 3).le).trans_eq (by field_simp)
  have hk : Integrable (fun y => G y / y^3) (volume.restrict (Ioi x)) := by
    apply (hj.const_mul C).mono' (hg.measurable.div (measurable_id.pow_const 3)).aestronglyMeasurable
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro y hy
    have hφ := hp.trans_le (hm le_rfl (hx.trans hy.le) (hx.trans hy.le))
    have hp' := (mul_nonneg hm₀.le (div_nonneg hφ.le (sq_nonneg y))).trans (hc y hy).1
    change ‖G y / y^3‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg hp']
    exact (hc y hy).2
  have hl := setIntegral_mono_on (hj.const_mul m) hk measurableSet_Ioi (fun y hy => (hc y hy).1)
  have hu := setIntegral_mono_on hk (hj.const_mul C) measurableSet_Ioi (fun y hy => (hc y hy).2)
  rw [integral_const_mul] at hl hu
  exact ⟨hk, hl, hu⟩

private theorem endpoint_bound (hg : Monotone G) (ht : Tendsto G atTop atTop)
    (hi : IntegrableOn (fun y => G y / y^3) (Ioi x))
    (hx : 0 < x) (hR : 1 ≤ R) (hb : 2 * G x ≤ G (R*x)) :
    G x / x^2 ≤ R^2 * costTail G x := by
  have hR' := one_pos.trans_le hR
  have hx' := le_mul_of_one_le_left hx.le hR
  have hm := hg.monotoneOn (Ici x)
  have hd := (costTail_difference hm hx le_rfl hx' hi).1
  have hp := costTail_pos ht hm (mul_pos hR' hx) hx' (hi.mono_set (Ioi_subset_Ioi hx'))
  have hk := (div_le_div_of_nonneg_right (show G x ≤ G (R*x) - G x by linarith only [hb])
    (sq_nonneg _)).trans (hd.trans (sub_le_self _ hp.le))
  calc
    _ = R^2 * (G x / (R*x)^2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hk (sq_nonneg _)

theorem Comparable.adjusted_tail (h : Comparable atTop G (fun x => x * φ x))
    (hg : Monotone G) (ht : Tendsto G atTop atTop)
    (hp : 0 < φ 1) (hm : MonotoneOn φ (Ici 1))
    (hi : IntegrableOn (fun y => φ y / y^2) (Ioi 1)) :
    (∀ᶠ x in atTop, IntegrableOn (fun y => G y / y^3) (Ioi x)) ∧
      Comparable atTop (costTail G) (continuousTail φ) := by
  obtain ⟨m,hm₀,C,hC,he⟩ := h
  obtain ⟨x₀,h₀⟩ := eventually_atTop.mp he
  have hb (x : ℝ) (hx : 1 ≤ x) (hx' : x₀ ≤ x) :=
    integral_bounds hg hp hm hi hm₀ hx (fun y hy => h₀ y (hx'.trans hy))
  let R := max 1 (2*C/m)
  have hR : 1 ≤ R := le_max_left ..
  have hr : 2*C ≤ R*m := (div_le_iff₀ hm₀).mp (le_max_right ..)
  have hd : 0 < 1 + R^2 := by positivity
  constructor
  · filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop x₀] with x hx hx'
    exact (hb x hx hx').1
  refine ⟨2*m/(1+R^2),by positivity,2*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop x₀] with x hx hx'
  obtain ⟨hj,hl,hu⟩ := hb x hx hx'
  have hx₀ := one_pos.trans_le hx
  have hxR := le_mul_of_one_le_left hx₀.le hR
  have hφ := hp.trans_le (hm le_rfl hx hx)
  have hX := mul_pos hx₀ hφ
  have hpos := (mul_pos hm₀ hX).trans_le (h₀ x hx').1
  have hdouble : 2 * G x ≤ G (R*x) := by
    calc
      _ ≤ 2 * (C * (x * φ x)) := mul_le_mul_of_nonneg_left (h₀ x hx').2 zero_le_two
      _ ≤ m * (R*x * φ x) := by
        rw [← mul_assoc]
        exact (mul_le_mul_of_nonneg_right hr hX.le).trans_eq (by ring)
      _ ≤ _ := (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hm hx (hx.trans hxR) hxR) (hx₀.le.trans hxR))
        hm₀.le).trans (h₀ _ (hx'.trans hxR)).1
  have hbound := endpoint_bound hg ht hj hx₀ hR hdouble
  have hid : costTail G x = 2 * (∫ v in Ioi x, G v / v^3) - G x / x^2 := rfl
  constructor
  · rw [div_mul_eq_mul_div,div_le_iff₀ hd]
    linarith only [hl,hid,hbound]
  · linarith only [hu,hid, div_nonneg hpos.le (sq_nonneg x)]

theorem Window.adjusted_sampled_tail {a K : ℝ} {L : Shift}
    (h : Window a L φ) (ha : 1 < a) (hg : 1 < a * L.d) (hK : 0 ≤ K) :
    (∀ᶠ x in atTop, IntegrableOn (fun y => costEnvelope φ K y / y^3) (Ioi x)) ∧
      Comparable atTop (costTail (costEnvelope φ K)) (continuousTail (lowerWeight φ)) := by
  have hp := h.lowerWeight_pos ha hg.le one_pos
  have hm := (h.lowerWeight_mono ha hg.le).mono (Ici_subset_Ioi.mpr one_pos)
  obtain ⟨_,_,_,_,hb⟩ := (h.minorant ha hg.le).tail_bounds ha hp hm one_pos one_pos
  exact (h.sampled_cost ha hg hK).adjusted_tail (costEnvelope_mono φ hK)
    (costEnvelope_tendsto φ hK) hp hm (hb 0 1 le_rfl (by simp) (by simp)).1

#print axioms Comparable.adjusted_tail
#print axioms Window.adjusted_sampled_tail

end Kirchhoff.Sharp
