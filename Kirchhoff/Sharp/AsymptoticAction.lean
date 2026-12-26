module

public import Kirchhoff.Gevrey.Necessary

@[expose] public section

/-!
# Common integrating factors for the modal actions

For every continuous majorant of the absolute logarithmic derivative
of the stiffness, the same damping factor controls every modal action.
The differentiation of an interval integral on the half-open strip
follows the pattern in Jianuo Xu, `Kirchhoff.Gevrey.NecessaryIntegral`.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter MeasureTheory Necessary
open scoped Topology

variable {X : Flow} {T s t : ℝ} {w : ℝ → ℝ}

structure Majorant (X : Flow) (T : ℝ) (w : ℝ → ℝ) : Prop where
  cont : ContinuousOn w (Ico 0 T)
  bounds : ∀ t ∈ Ico 0 T, |X.z t| ≤ X.c t * w t

namespace Majorant

theorem nonneg (hw : Majorant X T w) (h : X.Valid T) (ht : t ∈ Ico 0 T) :
    0 ≤ w t := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (hw.bounds _ ht)) (h.c_pos ht)

/-- Integral of the majorant up to time t. -/
def length (w : ℝ → ℝ) (t : ℝ) := ∫ v in (0:ℝ)..t, w v

def damp (w : ℝ → ℝ) (t : ℝ) := exp (-(length w t) / 4)

private theorem length_deriv (hw : Majorant X T w) (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (length w) (w t) (Ici 0) t := by
  obtain ⟨r, htr, hrT⟩ := exists_between ht.2
  have hi : IntervalIntegrable w volume 0 t :=
    (hw.cont.mono (show Icc 0 t ⊆ Ico 0 T from
      fun _ hx => ⟨hx.1, hx.2.trans_lt ht.2⟩)).intervalIntegrable_of_Icc ht.1
  have hc := hw.cont.mono (show Icc 0 r ⊆ Ico 0 T from
    fun _ hx => ⟨hx.1,hx.2.trans_lt hrT⟩)
  have hmem : t ∈ Icc 0 r := ⟨ht.1,htr.le⟩
  have := Fact.mk hmem
  have hd : HasDerivWithinAt (length w) (w t) (Icc 0 r) t :=
    intervalIntegral.integral_hasDerivWithinAt_right hi
      (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hc t hmem)
  exact hd.mono_of_mem_nhdsWithin
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds htr)))

theorem damp_deriv (hw : Majorant X T w) (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (damp w) (-(w t * damp w t)/4) (Ici 0) t := by
  apply ((length_deriv hw ht).neg.div_const 4).exp.congr_deriv
  simp only [damp, Pi.neg_apply]
  ring

private theorem action_slope (hw : Majorant X T w) (h : X.Valid T) (ht : t ∈ Ico 0 T) (n : ℕ) :
    -(X.b t) * X.tilt n t ≤ w t / 2 * X.D n t := by
  have hc := h.c_pos ht
  have hm := hw.nonneg h ht
  have hz := hw.bounds _ ht
  have hb : |X.b t| ≤ w t / (2*√(X.c t)) := by
    rw [Flow.b,abs_div,abs_of_pos (by positivity : 0 < 2*X.c t*√(X.c t))]
    exact (div_le_div_of_nonneg_right hz (by positivity)).trans_eq (by field_simp)
  have htilt : |X.tilt n t| ≤ X.y n t := by
    rw [abs_le, Flow.tilt, Flow.y]
    constructor <;> linarith only [sq_nonneg (X.p n t),
      mul_nonneg (mul_nonneg hc.le (sq_nonneg (freq n))) (sq_nonneg (X.q n t))]
  apply (le_abs_self _).trans
  rw [abs_mul,abs_neg]
  exact (mul_le_mul hb htilt (abs_nonneg _) (by positivity)).trans_eq (by
    rw [Flow.D]
    field_simp)

theorem action_damped (hw : Majorant X T w) (h : X.Valid T) (n : ℕ) :
    AntitoneOn (fun t => X.D n t * damp w t ^ 2) (Ico 0 T) := by
  let g := fun t => (-(X.b t) * X.tilt n t - w t/2 * X.D n t) * damp w t ^ 2
  have hd (t : ℝ) (ht : t ∈ Ico 0 T) :
      HasDerivWithinAt (fun t => X.D n t * damp w t ^ 2) (g t) (Ico 0 T) t := by
    apply (((h.D_deriv n ht).fun_mul ((damp_deriv hw ht).fun_pow 2)).mono
      Ico_subset_Ici_self).congr_deriv
    unfold g
    push_cast
    ring
  exact antitoneOn_of_hasDerivWithinAt_nonpos (f' := g) (convex_Ico ..)
    (fun _ ht => (hd _ ht).continuousWithinAt)
    (fun _ ht => (hd _ (interior_subset ht)).mono interior_subset)
    (fun _ ht => mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (action_slope hw h (interior_subset ht) n)) (sq_nonneg _))

theorem mass_damped (hw : Majorant X T w) (h : X.Valid T) (hs : s ∈ Ico 0 T)
    (ht : t ∈ Ico 0 T) (hst : s ≤ t) :
    X.M t * damp w t ≤ √X.C * (X.M s * damp w s) := by
  have hC := zero_lt_one.trans_le h.C_ge
  have hm : 0 ≤ X.M s := Real.sqrt_nonneg _
  have hd : 0 < damp w s := exp_pos _
  apply le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ) ≠ 0) (by positivity)
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hC.le,h.sq ht,h.sq hs]
  have h₁ := (h.mass t ht).mul_right (damp w t ^ 2)
  have h₂ := ((h.mass s hs).mul_right (damp w s ^ 2)).mul_left X.C
  rw [← h₁.tsum_eq, ← h₂.tsum_eq]
  refine h₁.summable.tsum_le_tsum (fun n => ?_) h₂.summable
  have he := (mul_le_mul_of_nonneg_right (h.D_comparison n ht).1 (sq_nonneg (damp w t)))
  rw [mul_assoc] at he
  have he' := he.trans (mul_le_mul_of_nonneg_left (action_damped hw h n hs ht hst)
    (Real.sqrt_nonneg _))
  have hh := he'.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (h.D_comparison n hs).2 (sq_nonneg _)) (Real.sqrt_nonneg _))
  rw [← mul_assoc, ← mul_assoc, Real.mul_self_sqrt hC.le] at hh
  change freq n ^ 2 * X.e n t * damp w t ^ 2 ≤ X.C * (freq n ^ 2 * X.e n s * damp w s ^ 2)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hh (sq_nonneg (freq n))).trans_eq (by ring)

theorem length_diverges (hw : Majorant X T w) (h : X.Valid T) (hb : X.Unbounded T) :
    Tendsto (length w) (𝓝[<] T) atTop := by
  have hg : MonotoneOn (length w) (Ico 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := w) (convex_Ico ..)
      (fun _ ht => (length_deriv hw ht).continuousWithinAt.mono Ico_subset_Ici_self)
      (fun _ ht => (length_deriv hw (interior_subset ht)).mono
        (interior_subset.trans Ico_subset_Ici_self))
      (fun _ ht => hw.nonneg h (interior_subset ht))
  apply tendsto_atTop.mpr
  intro B
  obtain ⟨t,ht,hM⟩ := hb (√X.C * (X.M 0 * damp w 0) / exp (-B/4))
  have hl : B ≤ length w t := by
    by_contra! hlt
    have he : exp (-B/4) ≤ damp w t := Real.exp_le_exp.mpr (by linarith only [hlt])
    exact ((div_lt_iff₀ (exp_pos _)).mp hM).not_ge
      ((mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _)).trans (mass_damped hw h h.zero ht ht.1))
  filter_upwards [Ico_mem_nhdsLT ht.2] with v hv
  exact hl.trans (hg ht ⟨ht.1.trans hv.1,hv.2⟩ hv.1)

theorem damp_zero (hw : Majorant X T w) (h : X.Valid T) (hb : X.Unbounded T) :
    Tendsto (damp w) (𝓝[<] T) (𝓝 0) := by
  have hl := (length_diverges hw h hb).atTop_div_const (by norm_num : (0:ℝ) < 4)
  change Tendsto (fun t => damp w t) (𝓝[<] T) (𝓝 0)
  simpa only [damp, Function.comp_def, neg_div] using
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hl))

theorem remaining {a B : ℝ} {f : ℝ → ℝ} (hs : s ∈ Ico 0 T)
    (he : Tendsto f (𝓝[<] T) (𝓝 0))
    (hd : ∀ t ∈ Ico s T, HasDerivWithinAt (fun t => a * f t) (-(w t * f t)) (Ici 0) t)
    (hb : ∀ t ∈ Ico s T, w t * f t ≤ B) :
    a * f s ≤ B * (T-s) := by
  let g := fun v => a * f v + B * v
  have hsub : Ico s T ⊆ Ici 0 := fun _ ht => hs.1.trans ht.1
  have hd' (t : ℝ) (ht : t ∈ Ico s T) :
      HasDerivWithinAt g (B - w t * f t) (Ico s T) t := by
    apply (((hd _ ht).fun_add ((hasDerivWithinAt_id t (Ici 0)).const_mul B)).mono
      hsub).congr_deriv
    ring
  have hg : MonotoneOn g (Ico s T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => B - w t * f t)
      (convex_Ico ..) (fun _ ht => (hd' _ ht).continuousWithinAt)
      (fun _ ht => (hd' _ (interior_subset ht)).mono interior_subset)
      (fun _ ht => sub_nonneg.mpr (hb _ (interior_subset ht)))
  have hi : Tendsto (fun t : ℝ => t) (𝓝[<] T) (𝓝 T) := tendsto_id'.mpr nhdsWithin_le_nhds
  have hg' : Tendsto g (𝓝[<] T) (𝓝 (B*T)) := by
    simpa only [g, mul_zero, zero_add] using (he.const_mul a).add (hi.const_mul B)
  have hle : g s ≤ B*T := by
    apply ge_of_tendsto hg'
    filter_upwards [Ico_mem_nhdsLT hs.2] with t ht
    exact hg ⟨le_rfl,hs.2⟩ ht ht.1
  unfold g at hle
  linarith only [hle]

#print axioms length_diverges
#print axioms action_damped
#print axioms remaining

end Majorant
end Kirchhoff.Sharp
