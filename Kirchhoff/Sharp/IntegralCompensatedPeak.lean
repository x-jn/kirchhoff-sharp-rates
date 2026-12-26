module

public import Kirchhoff.Sharp.IntegralCompensation
public import Kirchhoff.Sharp.IntegralLogPeak
public import Kirchhoff.Sharp.NecessaryPhysical
public import Kirchhoff.Sharp.AsymptoticLog

@[expose] public section

/-!
# Universal peaks for the compensated energy

The time normalization is h log(1/h). On a smooth physical solution
every strict fraction of 4r is a lower bound attained arbitrarily near
the singular time. The initial radius r refers to the squared exponential
weight exp(2r φ) in the spectral energy series.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {X : Flow} {T k q B r z d a : ℝ} {φ : ℝ → ℝ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

private theorem compensated_peak (hv : X.Valid T) (hu : X.Unbounded T)
    (hw : TailData X φ d) (hz : 0 < z) (hz' : z < 2*d) (ha : a < z)
    (hk : 0 < k) (hB : 0 < B)
    (hi : ∀ᶠ h in 𝓝[>] (0:ℝ), B * profileTime k q h ≤ X.F (T-h)) :
    ∃ᶠ h in 𝓝[>] (0:ℝ), a < h * log (1/h) * compensatedMoment X φ (T-h) := by
  obtain ⟨s,hs,hs'⟩ := exists_between ((div_lt_one hz).mpr ha)
  have hp := sub_pos.mpr ((div_lt_iff₀' hz).mp hs)
  obtain ⟨hj,hpk⟩ := log_relative_mass_frequent_at hv hk hB hi hs'
  obtain ⟨A,hA,hsplit⟩ := compensated_split hv hu hw hz hz'
  let J := fun h => logBudget (X.F (T-h)) h
  have hlim : Tendsto J (𝓝[>] (0:ℝ)) atTop :=
    tendsto_atTop_mono' _ hj ((profileTime_tendsto hk q).const_mul_atTop (mul_pos (half_pos hk) hB))
  have hu' := Flow.remaining_eventually (T := T)
    (P := fun _ t => z * X.M2 t ≤ X.F t * log (X.F t) * compensatedMoment X φ t + A)
    hsplit
  refine (hpk.and_eventually (hu'.and
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1))).and
      ((hlim.eventually (eventually_gt_atTop 0)).and
        (hlim.eventually (eventually_ge_atTop (A/(z*s-a)))))))).mono ?_
  rintro h ⟨hm,hupper,hh,hJ,herr⟩
  have hL := Real.log_pos ((one_lt_div hh.1).mpr hh.2)
  have hj' : J h * log (1/h) = X.F (T-h) * log (X.F (T-h)) := by
    unfold J logBudget
    rw [mul_assoc, div_mul_cancel₀ _ hL.ne']
  rw [← hj'] at hupper
  change s * J h < h * X.M2 (T-h) at hm
  apply (mul_lt_mul_iff_of_pos_right hJ).mp
  linarith only [mul_lt_mul_of_pos_left hm hz, mul_le_mul_of_nonneg_left hupper hh.1.le,
    (div_le_iff₀' hp).mp herr, mul_le_of_le_one_left hA hh.2.le]

/-- Every admitted initial radius forces a corresponding normalized
moment peak. No regularity assumption on φ enters the conclusion. -/
theorem necessary_compensated (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hr : 0 < r) (hw : Data φ r u₀ u₁) (hb : unbounded T u) :
    ∀ a : ℝ, a < 4*r → ∃ᶠ h in 𝓝[>] (0:ℝ),
      a < h * log (1/h) * compensatedMoment (Flow.physical T u) φ (T-h) := by
  intro a ha
  obtain ⟨z,hz,hz'⟩ := exists_between (max_lt ha (by positivity : 0 < 4*r))
  obtain ⟨ha',hz₀⟩ := max_lt_iff.mp hz
  obtain ⟨d,hd,hd'⟩ := exists_between (show z/2 < 2*r by linarith only [hz'])
  have ht := (hw.modal hu).spend_moment ((half_pos hz₀).trans hd) hd'
    (smooth_moment hu ⟨le_rfl,hT⟩ _)
  apply compensated_peak (valid hu hT) hb ht hz₀ (by linarith only [hd]) ha'
    (q := 2) one_pos one_pos
  filter_upwards [(smooth_growth hu hT hb).1.eventually (eventually_ge_atTop 1),
    Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with h hh ht'
  have hL := Real.log_pos ((one_lt_div ht'.1).mpr ht'.2)
  rw [profileTime, Real.rpow_neg_one, Real.rpow_two, one_mul, ← div_eq_inv_mul,
    div_le_iff₀' ht'.1]
  have he := (le_div_iff₀ (sq_pos_of_pos hL)).mp hh
  rw [one_mul] at he
  exact he

#print axioms necessary_compensated

end Kirchhoff.Sharp
