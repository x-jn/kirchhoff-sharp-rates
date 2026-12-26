module

public import Kirchhoff.Sharp.NecessaryVirialModes

@[expose] public section

/-!
# Uniform integral estimates on the terminal interval

A continuous function of the bounded stiffness is integrable up to
the terminal point even when the stiffness has no limit there.
The derivative comparison is made strictly before that point.
-/

noncomputable section
namespace Kirchhoff.Sharp.Virial

open Real Set Filter MeasureTheory Necessary
open scoped Topology

variable {X : Flow} {T t s K y ε B : ℝ} {g : ℝ → ℝ}

theorem stiffness_continuous (h : X.Valid T) : ContinuousOn X.c (Ico 0 T) :=
  fun _ ht => ((h.dc _ ht).mono Ico_subset_Ici_self).continuousWithinAt

theorem interval_integrable (h : X.Valid T) (ht : t ∈ Ico 0 T) (hg : Continuous g) :
    IntervalIntegrable (fun r => g (X.c r)) volume t T := by
  have hc := (hg.comp_continuousOn (stiffness_continuous h)).mono
    (show Ico t T ⊆ Ico 0 T from fun _ hr => ⟨ht.1.trans hr.1,hr.2⟩)
  obtain ⟨b,hb⟩ := ((show IsCompact (Icc (1:ℝ) X.C) from isCompact_Icc).image hg.norm).bddAbove
  apply (intervalIntegrable_iff_integrableOn_Ico_of_le ht.2.le).mpr
  have hi : IntegrableOn (fun _ => b) (Ico t T) volume := integrableOn_const (by finiteness)
  apply Integrable.mono' hi (hc.aestronglyMeasurable measurableSet_Ico)
  filter_upwards [ae_restrict_mem measurableSet_Ico] with r hr
  have hv : r ∈ Ico 0 T := ⟨ht.1.trans hr.1,hr.2⟩
  exact hb (mem_image_of_mem _ (show X.c r ∈ Icc 1 X.C from ⟨h.lower _ hv,h.upper _ hv⟩))

theorem extend (h : X.Valid T) (ht : t ∈ Ico 0 T) (hg : Continuous g)
    (he : ∀ s ∈ Ico t T, |∫ v in t..s, g (X.c v)| ≤ B) :
    ∀ s ∈ Icc t T, |∫ v in t..s, g (X.c v)| ≤ B := by
  intro s hs
  rcases hs.2.eq_or_lt with hst|hst
  · subst s
    have hc := intervalIntegral.continuousOn_primitive_interval'
      (interval_integrable h ht hg) left_mem_uIcc
    rw [uIcc_of_le ht.2.le] at hc
    have hm : Icc t T ∈ 𝓝[<] T := mem_of_superset (Ico_mem_nhdsLT ht.2) Ico_subset_Icc_self
    have hl := (hc T ⟨ht.2.le,le_rfl⟩).mono_of_mem_nhdsWithin hm
    exact le_of_tendsto hl.abs ((eventually_mem_set.mpr (Ico_mem_nhdsLT ht.2)).mono he)
  · exact he s ⟨hs.1,hst⟩

private theorem primitive_deriv (h : X.Valid T) (ht : t ∈ Ioo 0 T)
    (hs : s ∈ Ico t T) (hg : Continuous g) {r : ℝ} (hr : r ∈ Icc t s) :
    HasDerivWithinAt (fun b => ∫ v in t..b, g (X.c v)) (g (X.c r)) (Icc t s) r := by
  have hc := (hg.comp_continuousOn (stiffness_continuous h)).mono
    (show Icc t s ⊆ Ico 0 T from fun _ hw => ⟨ht.1.le.trans hw.1,hw.2.trans_lt hs.2⟩)
  have hi : IntervalIntegrable (fun v => g (X.c v)) volume t r :=
    (hc.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1
  have := Fact.mk hr
  exact intervalIntegral.integral_hasDerivWithinAt_right hi
    (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r) (hc r hr)

theorem integral_bound (h : X.Valid T) (hy : y ∈ Ioo 0 T)
    (hK : 0 < K) (hg : Continuous g) (hε : 0 ≤ ε)
    (he : ∀ s ∈ Ico (T-y) T, |slope X K y s - g (X.c s)| ≤ ε) :
    ∀ s ∈ Icc (T-y) T, |∫ v in (T-y)..s, g (X.c v)| ≤ (X.E / K + ε) * y := by
  let t := T-y
  have ht : t ∈ Ioo 0 T := ⟨sub_pos.mpr hy.2,sub_lt_self _ hy.1⟩
  apply extend h ⟨ht.1.le,ht.2⟩ hg
  intro s hs
  let F := fun r => value X K y r - ∫ v in t..r, g (X.c v)
  let G := fun r => slope X K y r - g (X.c r)
  have hd (r : ℝ) (hr : r ∈ Icc t s) : HasDerivWithinAt F (G r) (Icc t s) r := by
    have hr' : r ∈ Ioo 0 T := ⟨ht.1.trans_le hr.1,hr.2.trans_lt hs.2⟩
    exact (derivative h hr' hK hy.1).hasDerivWithinAt.sub (primitive_deriv h ht hs hg hr)
  have hb (r : ℝ) (hr : r ∈ Icc t s) : ‖G r‖ ≤ ε := by
    rw [Real.norm_eq_abs]
    exact he _ ⟨hr.1,hr.2.trans_lt hs.2⟩
  have hm := (convex_Icc (𝕜 := ℝ) t s).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hb (left_mem_Icc.mpr hs.1) (right_mem_Icc.mpr hs.1)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.1)] at hm
  have hl := hm.trans (mul_le_mul_of_nonneg_left
    (show s-t ≤ y by unfold t; linarith only [hs.2]) hε)
  unfold F at hl
  rw [intervalIntegral.integral_same,sub_zero] at hl
  have hp := value_bound h ⟨ht.1.le,ht.2⟩ hK hy.1
  have hq := value_bound h ⟨ht.1.le.trans hs.1,hs.2⟩ hK hy.1
  have heq : (X.E / K + ε) * y = 2*(y/(2*K)*X.E) + ε*y := by field_simp
  rw [heq,abs_le]
  rw [abs_le] at hp hq hl
  constructor <;> linarith only [hp.1,hp.2,hq.1,hq.2,hl.1,hl.2]

#print axioms interval_integrable
#print axioms integral_bound

end Kirchhoff.Sharp.Virial
