module

public import Kirchhoff.Sharp.Spatial
public import Kirchhoff.Sharp.SpatialCost

@[expose] public section

/-!
# The exact spectral radius in terms of ordinary derivatives

Normalize the derivative constant as A = (s/Q)^s. The positive scales
Q and the positive spectral radii have the same strict lower cuts.
Consequently their finite positive suprema coincide. No assertion of
interchangeability at the critical endpoint is used.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set

variable {s r R q t : ℝ} {f g : ℝ → ℝ}

theorem Spatial.Decay.scale (h : Spatial.Decay s R f) (hs : 0 < s) (hq : 0 < q)
    (hR : q < R) (hf : ContinuousOn f (Icc 0 π)) : SpatialScale s q f := by
  obtain ⟨hsp,hd⟩ := h.reconstruction hs (hq.trans hR) hf
  obtain ⟨C,hC,hb⟩ := h.moments_scale hs hq hR
  refine ⟨hsp,√(2/π) * C,by positivity,fun k x hx => ?_⟩
  apply (hd k x hx).trans
  apply (mul_le_mul_of_nonneg_left (hb k) (Real.sqrt_nonneg (2/π))).trans_eq
  ring

theorem SpatialScale.decay (hf : SpatialScale s R f) (hs : 0 < s) (hq : 0 < q)
    (hR : q < R) : Spatial.Decay s q f := by
  obtain ⟨hsp,C,hC,hb⟩ := hf
  let D := C * √(2/π) * π
  have hD : 0 < D := by unfold D; positivity
  have hR' := hq.trans hR
  have hr : (q/R)^2 < 1 :=
    pow_lt_one₀ (by positivity) ((div_lt_one hR').mpr hR) (by decide)
  have hp := sub_pos.mpr hr
  refine ⟨(2 * (D^(1/s:ℝ) * (1 - (q/R)^2)⁻¹))^s, by positivity, fun n => ?_⟩
  exact Spatial.cosh_bound hs hq hR hD (freq_pos n) (abs_nonneg _)
    (hsp.coeff_bounds hC (by positivity : 0 < (s/R)^s) hb n)

theorem SpatialScale.data (hf : SpatialScale s R f) (hg : SpatialScale s R g)
    (hs : 0 < s) (hq : 0 < q) (hR : q < R) : Data (weight (1/s) 0) q f g := by
  obtain ⟨t,ht,htr⟩ := exists_between hR
  exact data_gevrey_iff.mpr (Spatial.data_of_decay
    (hf.decay hs (hq.trans ht) htr) (hg.decay hs (hq.trans ht) htr) hs ht ht)

theorem Data.spatial_scale (h : Data (weight (1/s) 0) R f g) (hs : 0 < s) (hq : 0 < q)
    (hR : q < R) (hf : ContinuousOn f (Icc 0 π)) (hg : ContinuousOn g (Icc 0 π)) :
    SpatialScale s q f ∧ SpatialScale s q g := by
  obtain ⟨ha,hb⟩ := Spatial.decay_of_data (data_gevrey_iff.mp h)
  exact ⟨ha.scale hs hq hR hf,hb.scale hs hq hR hg⟩

/-- Strict lower cuts include the case of infinite radius. -/
theorem spatial_strict_iff (hs : 0 < s) (ht : 0 ≤ t)
    (hf : ContinuousOn f (Icc 0 π)) (hg : ContinuousOn g (Icc 0 π)) :
    (∃ x > t, Data (weight (1/s) 0) x f g) ↔
      ∃ x > t, SpatialScale s x f ∧ SpatialScale s x g := by
  constructor
  · rintro ⟨x,hx,h⟩
    obtain ⟨q,hq,hqx⟩ := exists_between hx
    exact ⟨q,hq,h.spatial_scale hs (ht.trans_lt hq) hqx hf hg⟩
  · rintro ⟨x,hx,h,k⟩
    obtain ⟨q,hq,hqx⟩ := exists_between hx
    exact ⟨q,hq,h.data k hs (ht.trans_lt hq) hqx⟩

def spatialRadii (s : ℝ) (f g : ℝ → ℝ) : Set ℝ :=
  {q | 0 < q ∧ SpatialScale s q f ∧ SpatialScale s q g}

/-- The actual finite spectral radius is the supremum of the spatial
scales. The hypotheses also witness nonemptiness and boundedness. -/
theorem Threshold.spatial_radius (h : Threshold (weight (1/s) 0) r R f g)
    (hr : 0 < r) (hs : 0 < s) (hf : ContinuousOn f (Icc 0 π)) (hg : ContinuousOn g (Icc 0 π)) :
    (spatialRadii s f g).Nonempty ∧ BddAbove (spatialRadii s f g) ∧
      sSup (spatialRadii s f g) = radius (weight (1/s) 0) f g := by
  have hp := h.radius_pos hr
  have hl := h.isLUB hr
  have hn : (spatialRadii s f g).Nonempty :=
    ⟨r/2,half_pos hr,h.1.spatial_scale hs (half_pos hr) (half_lt_self hr) hf hg⟩
  have hu : IsLUB (spatialRadii s f g) (radius (weight (1/s) 0) f g) := by
    constructor
    · intro x hx
      by_contra! hlt
      obtain ⟨q,hq,hd⟩ := (spatial_strict_iff hs hp.le hf hg).mpr ⟨x,hlt,hx.2⟩
      exact hq.not_ge (hl.1 ⟨(hp.trans hq).le,hd⟩)
    · intro x hx
      have hx' : 0 ≤ x := (half_pos hr).le.trans (hx (show r/2 ∈ spatialRadii s f g from
        ⟨half_pos hr,h.1.spatial_scale hs (half_pos hr) (half_lt_self hr) hf hg⟩))
      by_contra! hlt
      obtain ⟨q,hq,hgt,_⟩ := hl.exists_between hlt
      obtain ⟨y,hy,hy'⟩ := (spatial_strict_iff hs hx' hf hg).mp ⟨q,hgt,hq.2⟩
      exact hy.not_ge (hx ⟨hx'.trans_lt hy,hy'⟩)
  exact ⟨hn,⟨_,hu.1⟩,hu.sSup_eq⟩

/-- All fixed smooth states have the same supremal spatial scale,
equal to the spectral radius at the initial time. -/
theorem Threshold.spatial_radius_at {T : ℝ} {u : ℝ → ℝ → ℝ}
    (h : Threshold (weight (1/s) 0) r R f g) (hr : 0 < r) (hs : 0 < s)
    (hu : SmoothSolution u T f g) (ht : t ∈ Ico 0 T) :
    (spatialRadii s (u t) (velocity u t)).Nonempty ∧
      BddAbove (spatialRadii s (u t) (velocity u t)) ∧
      sSup (spatialRadii s (u t) (velocity u t)) = radius (weight (1/s) 0) f g := by
  have he := ((threshold_iff_initial hu ht).mpr h).spatial_radius hr hs
    (continuousOn_spaceSlice hu.smooth.continuousOn ht)
    (continuousOn_spaceSlice hu.continuousOn_velocity ht)
  rw [radius_eq_initial hu ht] at he
  exact he

#print axioms Threshold.spatial_radius_at
#print axioms SpatialScale.decay
#print axioms SpatialScale.data
#print axioms Data.spatial_scale
#print axioms spatial_strict_iff
#print axioms Threshold.spatial_radius

end Kirchhoff.Sharp
