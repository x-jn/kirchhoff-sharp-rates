module

public import Kirchhoff.Sharp.SpatialDecay
public import Kirchhoff.Sharp.SpatialSeries
public import Kirchhoff.Sharp.SpatialParts
public import Kirchhoff.PDE.SpaceIntegral
public import Kirchhoff.PDE.Strip

@[expose] public section

/-!
# Spectral and spatial Gevrey classes for the Dirichlet string

For continuous representatives on the closed string, positive spectral
radius is equivalent to the ordinary Gevrey bounds together with the
vanishing of all even derivatives at each endpoint. The equivalence is
at the level of classes. The proof permits a change of radius.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set
open scoped ContDiff

variable {s r R γ b T t : ℝ} {f g u₀ u₁ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}

theorem Spatial.Decay.reconstruction (h : Spatial.Decay s r f) (hs : 0 < s) (hr : 0 < r)
    (hf : ContinuousOn f (Icc 0 π)) :
    SpatialGevrey s f ∧ ∀ (k : ℕ) x, x ∈ Icc 0 π →
      |iteratedDerivWithin k f (Icc 0 π) x| ≤ √(2/π) * ∑' n, freq n^k * |coeff f n| := by
  obtain ⟨C,A,hC,hA,hm⟩ := h.moments hs hr
  have ha := Spatial.rapid_of_moments (a := coeff f) (fun k => (hm k).1)
  have ht : (0:ℝ) ∈ Ico 0 1 := ⟨le_rfl,zero_lt_one⟩
  have he := Spatial.eqOn_sineSeries hf (ha.summable ht)
  have hsm : ContDiff ℝ ∞ (sineSeries (coeff f)) := ha.smooth_sineSeries ht
  have hd (k : ℕ) {x : ℝ} (hx : x ∈ Icc 0 π) :
      iteratedDerivWithin k f (Icc 0 π) x = iteratedDeriv k (sineSeries (coeff f)) x :=
    (iteratedDerivWithin_congr (n := k) he hx).trans
      (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc pi_pos)
        (hsm.contDiffAt.of_le (by simp)) hx)
  have hb (k : ℕ) (x : ℝ) (hx : x ∈ Icc 0 π) :
      |iteratedDerivWithin k f (Icc 0 π) x| ≤ √(2/π) * ∑' n, freq n^k * |coeff f n| := by
    rw [hd _ hx]
    exact Spatial.derivative_le ha k (hm k).1 x
  refine ⟨⟨hsm.contDiffOn.congr he, ?_, √(2/π) * C, A, by positivity, hA, ?_⟩,hb⟩
  · intro j
    rw [hd _ (left_mem_Icc.mpr pi_pos.le), hd _ (right_mem_Icc.mpr pi_pos.le)]
    exact Spatial.even_boundary ha j
  · intro k x hx
    apply (hb k x hx).trans
    apply (mul_le_mul_of_nonneg_left (hm k).2 (Real.sqrt_nonneg (2/π))).trans_eq
    ring

theorem Spatial.Decay.spatial (h : Spatial.Decay s r f) (hs : 0 < s) (hr : 0 < r)
    (hf : ContinuousOn f (Icc 0 π)) : SpatialGevrey s f :=
  (h.reconstruction hs hr hf).1

theorem Data.spatial_gevrey (h : Data (weight (1/s) 0) r f g) (hs : 0 < s) (hr : 0 < r)
    (hf : ContinuousOn f (Icc 0 π)) (hg : ContinuousOn g (Icc 0 π)) :
    SpatialGevrey s f ∧ SpatialGevrey s g := by
  obtain ⟨h₁,h₂⟩ := Spatial.decay_of_data (data_gevrey_iff.mp h)
  exact ⟨h₁.spatial hs hr hf,h₂.spatial hs hr hg⟩

theorem SpatialGevrey.spectral (hf : SpatialGevrey s f) (hg : SpatialGevrey s g)
    (hs : 0 < s) : ∃ r > 0, Data (weight (1/s) 0) r f g := by
  obtain ⟨a,ha,hf'⟩ := hf.decay hs
  obtain ⟨b,hb,hg'⟩ := hg.decay hs
  have hm := lt_min ha hb
  have hhalf := half_lt_self hm
  exact ⟨min a b / 2, half_pos hm, data_gevrey_iff.mpr
    (Spatial.data_of_decay hf' hg' hs (hhalf.trans_le (min_le_left ..))
      (hhalf.trans_le (min_le_right ..)))⟩

theorem spatial_gevrey_iff (hs : 0 < s)
    (hf : ContinuousOn f (Icc 0 π)) (hg : ContinuousOn g (Icc 0 π)) :
    SpatialGevrey s f ∧ SpatialGevrey s g ↔ ∃ r > 0, Data (weight (1/s) 0) r f g := by
  constructor
  · exact fun h => h.1.spectral h.2 hs
  · rintro ⟨r,hr,hd⟩
    exact hd.spatial_gevrey hs hr hf hg

theorem gevrey_iff_spatial (hs : 0 < s)
    (hf : ContinuousOn f (Icc 0 π)) (hg : ContinuousOn g (Icc 0 π)) :
    (∃ r > 0, GevreyData s r f g) ↔ SpatialGevrey s f ∧ SpatialGevrey s g := by
  simp only [spatial_gevrey_iff hs hf hg, data_gevrey_iff]

/-- For a logarithmically corrected spectral threshold, the critical
ordinary Gevrey order is attained precisely for nonnegative log power. -/
theorem Threshold.spatial_iff (h : Threshold (weight γ b) r R f g) (hr : 0 < r)
    (hf : ContinuousOn f (Icc 0 π)) (hg : ContinuousOn g (Icc 0 π)) (hs : 0 < s) :
    SpatialGevrey s f ∧ SpatialGevrey s g ↔ 1/s < γ ∨ 1/s = γ ∧ 0 ≤ b := by
  rw [spatial_gevrey_iff hs hf hg]
  have ho := h.orders hr
  constructor
  · rintro ⟨x,hx,hd⟩
    rcases lt_trichotomy (1/s) γ with hlt|he|hgt
    · exact Or.inl hlt
    · exact Or.inr ⟨he,le_of_not_gt fun hb => ho.2 _ _ (Or.inr ⟨he.symm,hb⟩) x hx hd⟩
    · exact (ho.2 _ _ (Or.inl hgt) x hx hd).elim
  · rintro (hlt|⟨he,hb⟩)
    · exact ⟨r,hr,ho.1 _ _ (Or.inl hlt) r hr⟩
    rcases hb.eq_or_lt with hb|hb
    · subst b
      rw [he]
      exact ⟨r,hr,h.1⟩
    · exact ⟨r,hr,ho.1 _ _ (Or.inr ⟨he,hb⟩) r hr⟩

theorem spatial_iff_initial (hu : SmoothSolution u T u₀ u₁) (ht : t ∈ Ico 0 T)
    (hs : 0 < s) :
    SpatialGevrey s (u t) ∧ SpatialGevrey s (velocity u t) ↔
      SpatialGevrey s u₀ ∧ SpatialGevrey s u₁ := by
  have hz : (0:ℝ) ∈ Ico 0 T := ⟨le_rfl,ht.1.trans_lt ht.2⟩
  have hf : ContinuousOn u₀ (Icc 0 π) :=
    (continuousOn_spaceSlice hu.smooth.continuousOn hz).congr fun x hx => (hu.initial x hx).1.symm
  have hg : ContinuousOn u₁ (Icc 0 π) :=
    (continuousOn_spaceSlice hu.continuousOn_velocity hz).congr fun x hx => (hu.initial x hx).2.symm
  rw [spatial_gevrey_iff hs (continuousOn_spaceSlice hu.smooth.continuousOn ht)
    (continuousOn_spaceSlice hu.continuousOn_velocity ht), spatial_gevrey_iff hs hf hg]
  simp only [data_iff_initial hu ht]

theorem Threshold.spatial_at (h : Threshold (weight γ b) r R u₀ u₁) (hr : 0 < r)
    (hu : SmoothSolution u T u₀ u₁) (ht : t ∈ Ico 0 T) (hs : 0 < s) :
    SpatialGevrey s (u t) ∧ SpatialGevrey s (velocity u t) ↔
      1/s < γ ∨ 1/s = γ ∧ 0 ≤ b :=
  ((threshold_iff_initial hu ht).mpr h).spatial_iff hr
    (continuousOn_spaceSlice hu.smooth.continuousOn ht)
    (continuousOn_spaceSlice hu.continuousOn_velocity ht) hs

#print axioms Threshold.spatial_at
#print axioms Data.spatial_gevrey
#print axioms SpatialGevrey.spectral
#print axioms spatial_gevrey_iff
#print axioms gevrey_iff_spatial
#print axioms Threshold.spatial_iff
#print axioms spatial_iff_initial

end Kirchhoff.Sharp
