module

public import Kirchhoff.Sharp.AsymptoticQuarticSplit
public import Kirchhoff.Sharp.AsymptoticSupercritical

@[expose] public section

/-!
# Full divergence at the critical Sobolev index

In the case of zero defect the energy is tight. The quartic correction
therefore yields an arbitrarily small coefficient in the differential
inequality for a large first moment. Use one finite cutoff on each
compact interval before passing to the endpoint.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {T t s δ σ : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

namespace Quartic

theorem critical_diverges (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hb : unbounded T u) : Tendsto (Z (1/4) u) (𝓝[<] T) atTop := by
  let S := √(Flow.physical T u).C
  have hS : 0 < S := Real.sqrt_pos_of_pos (zero_lt_one.trans_le (valid hu hT).C_ge)
  apply tendsto_atTop.mpr
  intro B
  have hp : 0 < S * (|B| + 1) := by positivity
  have hδ : T - 2/(S * (|B| + 1)) < T := sub_lt_self _ (by positivity)
  filter_upwards [Ico_mem_nhdsLT hT, Ico_mem_nhdsLT hδ] with t ht hδt
  have ht' := (critical_lifespan hu hT hb).2 _ ht
  have hb' := (le_div_iff₀ hp).mp (show T - t ≤ 2/(S * (|B| + 1)) by
    linarith only [hδt.1])
  refine (le_abs_self B).trans ((le_add_of_nonneg_right zero_le_one).trans ?_)
  apply (mul_le_mul_iff_of_pos_left (mul_pos hS (sub_pos.mpr ht.2))).mp
  exact (show S * (T-t) * (|B| + 1) ≤ 2 by linarith only [hb']).trans ht'

private theorem inverse_bound {W W' : ℝ → ℝ} {L : ℝ} (hst : s ≤ t)
    (hs : 0 ≤ s)
    (hw : ∀ r ∈ Icc s t, 0 < W r)
    (hd : ∀ r ∈ Icc s t, HasDerivWithinAt W (W' r) (Ici 0) r)
    (hl : ∀ r ∈ Icc s t, |W' r| ≤ L * W r ^ 2) :
    1/W s ≤ 1/W t + L * (t-s) := by
  have hi (r : ℝ) (hr : r ∈ Icc s t) :
      HasDerivWithinAt (fun v => (W v)⁻¹) (-(W' r) / W r^2) (Icc s t) r :=
    ((hd _ hr).inv (hw r hr).ne').mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs))
  have hn (r : ℝ) (hr : r ∈ Icc s t) : ‖-(W' r) / W r^2‖ ≤ L := by
    rw [Real.norm_eq_abs,abs_div,abs_neg,abs_of_nonneg (sq_nonneg (W r)),
      div_le_iff₀ (pow_pos (hw r hr) 2)]
    exact hl r hr
  have hb := (convex_Icc (𝕜 := ℝ) s t).norm_image_sub_le_of_norm_hasDerivWithin_le
    hi hn (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hst)] at hb
  rw [one_div,one_div]
  linarith only [(abs_le.mp hb).1]

theorem late_bounds (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hb : unbounded T u) (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (hD : ∀ D > 0, TailEnergyBound (Flow.physical T u) T D) :
    let X := Flow.physical T u
    ∀ᶠ r in 𝓝[<] T, ∀ F : Finset ℕ,
      |linear b X F r - X.z r| ≤ δ →
      Z (1/4) u r ≤ √X.C * linear Flow.D X F r + δ →
      linear Flow.D X F r ≤ √X.C * Z (1/4) u r →
      0 < Z (1/4) u r ∧ 0 < modified X F r ∧
      Z (1/4) u r ≤ 4 * √X.C * modified X F r ∧
      modified X F r ≤ 2 * √X.C * Z (1/4) u r ∧
      |slope X F r| ≤ 12 * δ * modified X F r ^ 2 := by
  let X := Flow.physical T u
  have h : X.Valid T := valid hu hT
  have hC : 0 < √X.C := Real.sqrt_pos_of_pos (zero_lt_one.trans_le h.C_ge)
  obtain ⟨A,hA⟩ := pair_small h (half_pos hδ) hD
  have hz := critical_diverges hu hT hb
  filter_upwards [hA,Ico_mem_nhdsLT hT,
    hz.eventually (eventually_ge_atTop (1 + √X.C * (1+|2*A/δ|)))] with r hpair hr hZ F he h₁ h₂
  let Y := linear Flow.D X F r
  have h₃ : 1+|2*A/δ| ≤ Y := by
    apply (mul_le_mul_iff_of_pos_left hC).mp
    unfold Y
    linarith only [hZ,hδ',h₁]
  have hY : 1 ≤ Y := (le_add_of_nonneg_right (abs_nonneg _)).trans h₃
  have hsmall : 2*A ≤ Y*δ := (div_le_iff₀ hδ).mp
    ((le_abs_self _).trans ((le_add_of_nonneg_left zero_le_one).trans h₃))
  have hk : bilinear pairAction X F r ≤ δ * Y := by
    change 2*A ≤ linear Flow.D X F r * δ at hsmall
    unfold Y
    linarith only [hpair F,hsmall]
  obtain ⟨hl,hh,hn⟩ := modified_bounds h hr F hδ hδ' hY hk he
  have hZ' := (show (1:ℝ) ≤ 1 + √X.C * (1+|2*A/δ|) by
    exact le_add_of_nonneg_right (by positivity)).trans hZ
  have hY' : 1 ≤ linear Flow.D X F r := hY
  refine ⟨zero_lt_one.trans_le hZ', by linarith only [hl,hY'],?_,?_,hn⟩
  · linarith only [hZ',h₁,hδ',mul_le_mul_of_nonneg_left hl hC.le]
  · linarith only [h₂,hh]

theorem late_critical (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hb : unbounded T u) (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (hD : ∀ D > 0, TailEnergyBound (Flow.physical T u) T D) :
    let X := Flow.physical T u
    ∀ᶠ s in 𝓝[<] T, 1 ≤ 24 * √X.C * δ * ((T-s) * Z (1/4) u s) := by
  let X := Flow.physical T u
  have h : X.Valid T := valid hu hT
  have hC : 0 < √X.C := Real.sqrt_pos_of_pos (zero_lt_one.trans_le h.C_ge)
  obtain ⟨r₀,hr₀,hgood⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (late_bounds hu hT hb hδ hδ' hD)
  have hz := critical_diverges hu hT hb
  filter_upwards [Ico_mem_nhdsLT hT,Ioo_mem_nhdsLT hr₀,
    hz.eventually (eventually_gt_atTop (0:ℝ))] with s hs hr₀s hZs
  have hl : Tendsto (fun t => 4 * √X.C * (Z (1/4) u t)⁻¹ + 12 * δ * (T-s))
      (𝓝[<] T) (𝓝 (12 * δ * (T-s))) := by
    simpa only [Pi.inv_apply,mul_zero,zero_add] using
      ((hz.inv_tendsto_atTop).const_mul (4 * √X.C)).add_const (12 * δ * (T-s))
  have hinv : 1/(2 * √X.C * Z (1/4) u s) ≤ 12 * δ * (T-s) := by
    apply ge_of_tendsto hl
    filter_upwards [Ico_mem_nhdsLT hs.2] with t ht
    have ht' : t ∈ Ico 0 T := ⟨hs.1.trans ht.1,ht.2⟩
    obtain ⟨F,hF⟩ := uniform_cut hu hT hδ hs ht'
    have hsub : Icc s t ⊆ Ioo r₀ T :=
      fun _ hr => ⟨hr₀s.1.trans_le hr.1,hr.2.trans_lt ht.2⟩
    have hk (r : ℝ) (hr : r ∈ Icc s t) :=
      hgood (hsub hr) F (hF r hr).1 (hF r hr).2.1 (hF r hr).2.2
    have hsub' : Icc s t ⊆ Ico 0 T := fun _ hr => ⟨hs.1.trans hr.1,hr.2.trans_lt ht.2⟩
    have hi := inverse_bound (W := modified X F) (W' := slope X F) (L := 12*δ)
      ht.1 hs.1 (fun _ hr => (hk _ hr).2.1)
      (fun _ hr => modified_deriv h (hsub' hr) F) (fun _ hr => (hk _ hr).2.2.2.2)
    obtain ⟨_,hws,_,hs',_⟩ := hk _ (left_mem_Icc.mpr ht.1)
    obtain ⟨hzt,hwt,ht'',_,_⟩ := hk _ (right_mem_Icc.mpr ht.1)
    refine ((one_div_le_one_div_of_le hws hs').trans hi).trans (add_le_add ?_
      (mul_le_mul_of_nonneg_left (show t-s ≤ T-s by linarith only [ht.2]) (by positivity)))
    rw [← div_eq_mul_inv,div_le_div_iff₀ hwt hzt,one_mul]
    exact ht''
  have h₁ := (div_le_iff₀ (by positivity : 0 < 2 * √X.C * Z (1/4) u s)).mp hinv
  exact h₁.trans_eq (by ring)

end Quartic

/-- Along every classical singular solution, even at the critical
index, the squared norm grows faster than the reciprocal lifetime. -/
theorem universal_critical (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hb : unbounded T u) :
    Tendsto (fun d => d * Z (1/4) u (T-d)) (𝓝[>] (0:ℝ)) atTop := by
  obtain ⟨p,q,h⟩ := trace_pair hu hT
  rcases lt_or_eq_of_le h.bound with hdef|hzero
  · simpa only [show (4:ℝ)*(1/4) = 1 by norm_num, Real.rpow_one] using
      (h.superlinear hu hT hdef).2 (1/4) (by norm_num)
  have hD : ∀ D > 0, TailEnergyBound (Flow.physical T u) T D := by
    intro D hD
    exact TailEnergyBound.of_trace hu hT h.coord h.psum h.qsum (by linarith only [hD,hzero])
  let X := Flow.physical T u
  have hC : 0 < √X.C := Real.sqrt_pos_of_pos (zero_lt_one.trans_le (valid hu hT).C_ge)
  have hsub : Tendsto (fun y => T-y) (𝓝[>] (0:ℝ)) (𝓝[<] T) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id'.mpr nhdsWithin_le_nhds
      simpa only [sub_zero] using hid.const_sub T
    · filter_upwards [self_mem_nhdsWithin] with y hy using sub_lt_self T hy
  refine tendsto_atTop.mpr fun B => ?_
  let δ := min (1/2) (1/(24 * √X.C * (|B|+1)))
  have hδ : 0 < δ := by unfold δ; positivity
  have hk : 24 * √X.C * δ * (|B|+1) ≤ 1 := by
    have hd : δ ≤ 1/(24 * √X.C * (|B|+1)) := min_le_right ..
    have he := (le_div_iff₀ (by positivity : 0 < 24 * √X.C * (|B|+1))).mp hd
    linarith only [he]
  filter_upwards [hsub.eventually (Quartic.late_critical hu hT hb hδ (min_le_left ..) hD)]
    with d hd
  rw [sub_sub_cancel] at hd
  refine (le_abs_self B).trans ((le_add_of_nonneg_right zero_le_one).trans ?_)
  exact (mul_le_mul_iff_of_pos_left (by positivity : 0 < 24 * √X.C * δ)).mp (hk.trans hd)

theorem universal_sobolev (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hb : unbounded T u) (hσ : 1/4 ≤ σ) :
    Tendsto (fun d => d^(4*σ) * Z σ u (T-d)) (𝓝[>] (0:ℝ)) atTop := by
  rcases hσ.eq_or_lt with rfl|hlt
  · simpa only [show (4:ℝ)*(1/4) = 1 by norm_num, Real.rpow_one] using
      universal_critical hu hT hb
  exact universal_supercritical hu hT hb hlt

#print axioms Quartic.late_critical
#print axioms universal_critical
#print axioms universal_sobolev

end Kirchhoff.Sharp
