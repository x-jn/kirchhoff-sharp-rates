module

public import Kirchhoff.Sharp.IntegralCompensatedRate
public import Kirchhoff.Sharp.IntegralCompensatedPeak

@[expose] public section

/-!
# Two-sided compensated growth on optimal trajectories

Combining the spectral upper estimate and the corrected modal estimate
proves that the normalization in the universal peak theorem is attained
on the whole terminal interval of any trajectory with two-sided mass bounds.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {T γ b r : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

theorem compensated_order (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hγ : 0 < γ) (hγ' : γ < 1) (hr : 0 < r) (hw : Data (weight γ b) r u₀ u₁)
    (hb : unbounded T u)
    (hM : Comparable (𝓝[>] (0:ℝ)) (fun h => M u (T-h)) (rate γ b)) :
    Comparable (𝓝[>] (0:ℝ)) (fun h => compensatedMoment (Flow.physical T u) (weight γ b) (T-h))
      (fun h => 1 / (h * log (1/h))) := by
  let X := Flow.physical T u
  let k := (1+γ)/(1-γ)
  let q := 2*b/(1-γ)
  have hk : 0 < k := div_pos (by positivity) (sub_pos.mpr hγ')
  have hv : X.Valid T := valid hu hT
  have htail := (hw.modal hu).half (fourth_moment hu hv.zero)
  obtain ⟨A,_,hsplit⟩ := compensated_split hv hb htail hr (by linarith only [hr])
  have hs := Flow.remaining_eventually (T := T)
    (P := fun _ t => r * X.M2 t ≤ X.F t * log (X.F t) * compensatedMoment X (weight γ b) t + A)
    hsplit
  have hI := Flow.remaining_eventually (T := T) (P := fun _ t => 1 < X.F t)
    ((cumulative_diverges hv hb).eventually (eventually_gt_atTop 1))
  obtain ⟨_,_,D,hD,hi⟩ := mass_primitive_remaining hv hγ hγ' hM
  have hi' : ∀ᶠ h in 𝓝[>] (0:ℝ), X.F (T-h) ≤ D * profileTime k q h := by
    filter_upwards [hi] with h hh
    simpa only [profileTime,k,q,neg_div] using hh.2
  obtain ⟨a,ha,C,_,hm⟩ := hM
  obtain ⟨K,hK⟩ := compensated_upper (b := b) (C := C) hv hγ hγ' (hm.mono fun _ hx => hx.2)
  have hlim := (profile_log_ratio hD k q).eventually_lt_const (lt_add_one k)
  have hlarge := ((rate_tendsto hγ' b).atTop_pow₀ (by decide : (2:ℕ) ≠ 0)).eventually
    (eventually_ge_atTop (A/(r*a^2/2)))
  refine ⟨(r*a^2/2)/(D*(k+1)), by positivity, max K 1, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  filter_upwards [hm,hK,hs,hI,hi',hlim,hlarge,Ioo_mem_nhdsGT hT,
    Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1),
    (rate_tendsto hγ' b).eventually (eventually_gt_atTop 0)]
    with h hm' hK' hs' hF hi'' hl hA ht hh hf
  have hh' := hh.1
  have hL := log_pos ((one_lt_div hh').mpr hh.2)
  have hL' := mul_pos hh' hL
  have hF' := zero_lt_one.trans hF
  have h₁ := pow_le_pow_left₀ (mul_pos ha hf).le hm'.1 2
  change (a * rate γ b h)^2 ≤ X.M (T-h)^2 at h₁
  rw [hv.sq ⟨(sub_pos.mpr ht.2).le, sub_lt_self _ ht.1⟩,mul_pow] at h₁
  have h₂ : (r*a^2/2)*rate γ b h^2 ≤
      X.F (T-h) * log (X.F (T-h)) * compensatedMoment X (weight γ b) (T-h) := by
    linarith only [hs',mul_le_mul_of_nonneg_left h₁ hr.le,
      (div_le_iff₀' (by positivity : 0 < r*a^2/2)).mp hA]
  have hp := (pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) h₂)
    (mul_pos hF' (log_pos hF)).le).le
  have hlg := (log_le_log hF' hi'').trans ((div_lt_iff₀ hL).mp hl).le
  have h₃ := mul_le_mul hi'' hlg (log_pos hF).le (hF'.le.trans hi'')
  rw [show profileTime k q h = _ from profileTime_rate_sq hγ' b hh' hh.2] at h₃
  constructor
  · rw [← mul_div_assoc, mul_one, div_le_iff₀ hL', div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hf)
    exact (h₂.trans (mul_le_mul_of_nonneg_right h₃ hp)).trans_eq (by ring)
  · rw [← mul_div_assoc, mul_one, le_div_iff₀' hL']
    exact hK'.trans (le_max_left _ _)

#print axioms compensated_order

end Kirchhoff.Sharp
