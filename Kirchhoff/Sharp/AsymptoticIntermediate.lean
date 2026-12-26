module

public import Kirchhoff.Sharp.AsymptoticHalfPeak

@[expose] public section

/-!
# A common set of peaks above the eighth power

For every higher order the normalized moment diverges along the
entire set of eighth-power peaks, independently of the order chosen.
The small-tail argument is needed only in the case of zero defect.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {T σ : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

theorem universal_peak_set (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hσ : 1/8 < σ) (B : ℝ) :
    ∀ᶠ d in 𝓝[>] (0:ℝ),
      1 < √(√(1 + 2 * doubledEnergy u 0)) * (d^(1/2:ℝ) * Z (1/8) u (T-d)) →
      B < d^(4*σ) * Z σ u (T-d) := by
  obtain ⟨p,q,h⟩ := trace_pair hu hT
  rcases lt_or_eq_of_le h.bound with hdef|hzero
  · exact ((h.superlinear hu hT hdef).2 σ (by linarith only [hσ])).eventually
      (eventually_gt_atTop B) |>.mono fun _ hd _ => hd
  let X := Flow.physical T u
  let S := √X.C
  have hv : X.Valid T := valid hu hT
  have hS : 0 < S := Real.sqrt_pos_of_pos (zero_lt_one.trans_le hv.C_ge)
  have hg := tendsto_rpow_atTop (show 0 < 8*σ-1 by linarith only [hσ])
  obtain ⟨A,hA,hB⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hg.eventually (eventually_gt_atTop (2 * S * B)))).exists
  let D := 1/(4*S*A)
  have hD : 0 < D := by unfold D; positivity
  have hD' : S*(A*D) = 1/4 := by unfold D; field_simp
  have htail : TailEnergyBound X T D :=
    TailEnergyBound.of_trace hu hT h.coord h.psum h.qsum (by linarith only [hD,hzero])
  obtain ⟨L,hL⟩ := split_frequency (fun n => freq n ^ (1/2:ℝ))
    (fun n => Real.rpow_pos_of_pos (freq_pos _) _) hv htail hA
    (show 1 < 8*σ by linarith only [hσ])
  have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id'.mpr nhdsWithin_le_nhds
  have hsub : Tendsto (fun y => T-y) (𝓝[>] (0:ℝ)) (𝓝[<] T) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [sub_zero] using hid.const_sub T
    · filter_upwards [self_mem_nhdsWithin] with y hy using sub_lt_self T hy
  have hc := ((hid.rpow_const (p := 1/2) (Or.inr (by norm_num))).mul_const L).const_mul S
  rw [Real.zero_rpow (by norm_num : (1:ℝ)/2 ≠ 0),zero_mul,mul_zero] at hc
  filter_upwards [self_mem_nhdsWithin,hsub.eventually hL,
    hsub.eventually (show ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T from Ico_mem_nhdsLT hT),
    hc.eventually_le_const (by norm_num : (0:ℝ) < 1/4)] with d hd hcut ht hsmall hpeak
  have hd' : 0 < d := hd
  have hs : HasSum (fun n => (freq n ^ (1/2:ℝ)) ^ (8*σ) * X.e n (T-d)) (Z σ u (T-d)) := by
    refine (smooth_Z_sum hu ht σ).congr_fun fun n => ?_
    rw [← Real.rpow_mul (freq_pos _).le,show (1:ℝ)/2*(8*σ) = 4*σ by ring]
  have hup := hcut _ _ _ (Real.rpow_pos_of_pos hd' (1/2)) (Quartic.half_sum hu ht) hs
  rw [← Real.rpow_mul hd'.le,show (1:ℝ)/2*(8*σ) = 4*σ by ring] at hup
  change 1 < S*(d^(1/2:ℝ)*Z (1/8) u (T-d)) at hpeak
  have haux : 1/2 ≤ S*(d^(1/2:ℝ)*Z (1/8) u (T-d))-S*(A*D+d^(1/2:ℝ)*L) := by
    linarith only [hpeak,hD',hsmall]
  have haux' := mul_le_mul_of_nonneg_left haux (Real.rpow_pos_of_pos hA (8*σ-1)).le
  apply (mul_lt_mul_iff_of_pos_left hS).mp
  linarith only [hB,haux',mul_le_mul_of_nonneg_left hup hS.le]

theorem universal_fractional_peaks (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hb : unbounded T u) (hσ : 1/8 < σ) (B : ℝ) :
    ∃ᶠ d in 𝓝[>] (0:ℝ), B < d^(4*σ) * Z σ u (T-d) :=
  ((universal_eighth_peaks hu hT hb).and_eventually (universal_peak_set hu hT hσ B)).mono
    fun _ hd => hd.2 hd.1

#print axioms universal_peak_set
#print axioms universal_fractional_peaks

end Kirchhoff.Sharp
