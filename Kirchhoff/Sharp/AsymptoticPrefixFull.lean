module

public import Kirchhoff.Sharp.AsymptoticPrefixLifespan

@[expose] public section

/-!
# Pointwise lower bounds at and above the eighth power

The critical moment has a positive normalized lower limit. For
each strictly higher power the normalized moment tends to infinity.
The argument separates positive terminal defect from tight energy.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {T σ α : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

namespace Prefix

def factor (X : Flow) := √(2*K X) * A X

theorem factor_pos {X : Flow} (h : X.Valid T) (hE : 0 < X.E) : 0 < factor X :=
  mul_pos (Real.sqrt_pos_of_pos (mul_pos (by norm_num) (K_pos X))) (A_pos h hE)

end Prefix

/-- A positive lower limit for the half-frequency moment without any
smallness hypothesis on the conserved energy. -/
theorem universal_eighth_lower (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hb : unbounded T u) (hα : α < 1) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), α ≤ Prefix.factor (Flow.physical T u) *
      (d^(1/2:ℝ) * Z (1/8) u (T-d)) := by
  obtain ⟨p,q,h⟩ := trace_pair hu hT
  let X := Flow.physical T u
  have hv : X.Valid T := valid hu hT
  have hp := Prefix.factor_pos hv (hv.E_pos hb)
  rcases lt_or_eq_of_le h.bound with hdef|hzero
  · have hg : Tendsto (fun d => d^(1/2:ℝ) * Z (1/8) u (T-d)) (𝓝[>] (0:ℝ)) atTop := by
      simpa only [show (4:ℝ)*(1/8) = 1/2 by norm_num] using
        (h.superlinear hu hT hdef).2 (1/8) (by norm_num)
    filter_upwards [hg.eventually (eventually_ge_atTop (α/Prefix.factor X))] with d hd
    exact (div_le_iff₀' hp).mp hd
  have hD : ∀ D > 0, TailEnergyBound X T D := by
    intro D hD
    exact TailEnergyBound.of_trace hu hT h.coord h.psum h.qsum (by linarith only [hD,hzero])
  obtain ⟨B,_,hl⟩ := Prefix.late_lifespan hu hT hb hD
  have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id'.mpr nhdsWithin_le_nhds
  have hc := ((hid.rpow_const (p := 1/2) (Or.inr (by norm_num))).const_mul
    (√(2*Prefix.K X))).mul_const (1+B)
  rw [Real.zero_rpow (by norm_num : (1:ℝ)/2 ≠ 0),mul_zero,zero_mul] at hc
  filter_upwards [hl,hc.eventually_le_const (sub_pos.mpr hα)] with d hd hsmall
  change 1 ≤ √(2*Prefix.K X) * d^(1/2:ℝ) * (1+B+Prefix.A X * Z (1/8) u (T-d)) at hd
  change α ≤ Prefix.factor X * (d^(1/2:ℝ) * Z (1/8) u (T-d))
  unfold Prefix.factor
  linarith only [hd,hsmall]

theorem universal_eighth (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hb : unbounded T u) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), 1 ≤ 2 * Prefix.factor (Flow.physical T u) *
      (d^(1/2:ℝ) * Z (1/8) u (T-d)) := by
  filter_upwards [universal_eighth_lower hu hT hb (by norm_num : (1:ℝ)/2 < 1)] with d hd
  linarith only [hd]

/-- Full divergence for each order strictly above the eighth power. -/
theorem universal_fractional (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hb : unbounded T u) (hσ : 1/8 < σ) :
    Tendsto (fun d => d^(4*σ) * Z σ u (T-d)) (𝓝[>] (0:ℝ)) atTop := by
  obtain ⟨p,q,h⟩ := trace_pair hu hT
  rcases lt_or_eq_of_le h.bound with hdef|hzero
  · exact (h.superlinear hu hT hdef).2 σ (by linarith only [hσ])
  apply tendsto_atTop.mpr
  intro B
  let X := Flow.physical T u
  let S := 2 * Prefix.factor X
  have hv : X.Valid T := valid hu hT
  have hS : 0 < S := mul_pos (by norm_num) (Prefix.factor_pos hv (hv.E_pos hb))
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
    hc.eventually_le_const (by norm_num : (0:ℝ) < 1/4),universal_eighth hu hT hb] with d hd hcut ht hsmall hpeak
  have hd' : 0 < d := hd
  have hs : HasSum (fun n => (freq n ^ (1/2:ℝ)) ^ (8*σ) * X.e n (T-d)) (Z σ u (T-d)) := by
    refine (smooth_Z_sum hu ht σ).congr_fun fun n => ?_
    rw [← Real.rpow_mul (freq_pos _).le,show (1:ℝ)/2*(8*σ) = 4*σ by ring]
  have hup := hcut _ _ _ (Real.rpow_pos_of_pos hd' (1/2)) (Quartic.half_sum hu ht) hs
  rw [← Real.rpow_mul hd'.le,show (1:ℝ)/2*(8*σ) = 4*σ by ring] at hup
  change 1 ≤ S*(d^(1/2:ℝ)*Z (1/8) u (T-d)) at hpeak
  have haux : 1/2 ≤ S*(d^(1/2:ℝ)*Z (1/8) u (T-d))-S*(A*D+d^(1/2:ℝ)*L) := by
    linarith only [hpeak,hD',hsmall]
  have haux' := mul_le_mul_of_nonneg_left haux (Real.rpow_pos_of_pos hA (8*σ-1)).le
  apply (mul_le_mul_iff_of_pos_left hS).mp
  linarith only [hB,haux',mul_le_mul_of_nonneg_left hup hS.le]

#print axioms universal_eighth_lower
#print axioms universal_eighth
#print axioms universal_fractional

end Kirchhoff.Sharp
