module

public import Kirchhoff.Sharp.AsymptoticPrefixUniform
public import Kirchhoff.Sharp.AsymptoticHalfPeak

@[expose] public section

/-!
# A lifespan bound at the half-frequency moment

The inverse square of the shifted finite energy has a uniform
Lipschitz bound. The frequent estimate at the eighth power forces
the limiting endpoint contribution to vanish. A new cutoff may be
chosen for every pair of endpoints.
-/

noncomputable section
namespace Kirchhoff.Sharp.Prefix

open Real Set Filter Necessary
open scoped Topology

variable {X : Flow} {T r t U B d e : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

theorem K_pos (X : Flow) : 0 < K X := by unfold K; positivity

theorem A_pos (h : X.Valid T) (hE : 0 < X.E) : 0 < A X :=
  add_pos (zero_lt_one.trans_le h.C_ge) (by positivity)

private theorem inverse_sq {Y Y' : ℝ → ℝ} {L : ℝ} (hrt : r ≤ t) (hr : 0 ≤ r)
    (hy : ∀ v ∈ Icc r t, 0 < Y v)
    (hd : ∀ v ∈ Icc r t, HasDerivWithinAt Y (Y' v) (Ici 0) v)
    (hl : ∀ v ∈ Icc r t, |Y' v| ≤ L * Y v ^ 3) :
    1 / Y r ^ 2 ≤ 1 / Y t ^ 2 + 2 * L * (t-r) := by
  have hi (v : ℝ) (hv : v ∈ Icc r t) :
      HasDerivWithinAt (fun x => (Y x ^ 2)⁻¹) (-(2 * Y v * Y' v) / (Y v ^ 2)^2)
        (Icc r t) v := by
    apply ((((hd _ hv).fun_pow 2).inv (pow_ne_zero _ (hy v hv).ne')).mono
      (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hr))).congr_deriv
    norm_num
  have hn (v : ℝ) (hv : v ∈ Icc r t) :
      ‖-(2 * Y v * Y' v) / (Y v ^ 2)^2‖ ≤ 2 * L := by
    have hp := hy v hv
    rw [Real.norm_eq_abs,abs_div,abs_neg,abs_of_nonneg (sq_nonneg (Y v ^ 2)),
      abs_mul,abs_of_pos (by positivity : 0 < 2 * Y v),div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (hl v hv) (by positivity : 0 ≤ 2 * Y v)).trans_eq
      (by ring)
  have hb := (convex_Icc (𝕜 := ℝ) r t).norm_image_sub_le_of_norm_hasDerivWithin_le
    hi hn (left_mem_Icc.mpr hrt) (right_mem_Icc.mpr hrt)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hrt)] at hb
  rw [one_div,one_div]
  linarith only [(abs_le.mp hb).1]

private theorem terminal_estimate (he : 0 < e)
    (hv : 0 < U) {Zt : ℝ} (hz : Zt ≤ 2 * √X.C * U)
    (hp : 1 ≤ √X.C * (e^(1/2:ℝ) * Zt)) :
    1 / U^2 ≤ 4 * (√X.C)^4 * e := by
  have hk := hp.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hz (Real.rpow_pos_of_pos he _).le) (sqrt_nonneg _))
  have hi := pow_le_pow_left₀ zero_le_one hk 2
  rw [one_pow,mul_pow,mul_pow,Quartic.half_mul he] at hi
  rw [div_le_iff₀ (pow_pos hv 2)]
  linarith only [hi]

theorem interval_lifespan (h : X.Valid T) (hr : 0 ≤ r) (ht : t < T)
    (hrt : r ≤ t) (hd : t-r ≤ d) (he : 0 < e) (Zt : ℝ → ℝ)
    (hk : ∀ v ∈ Icc r t, Control X v (Zt v))
    (hl : ∀ v ∈ Icc r t, ∀ N, moment X N v ≤ 2 * √X.C * (B + W X N v))
    (hp : 1 ≤ √X.C * (e^(1/2:ℝ) * Zt t)) :
    1 ≤ (4 * (√X.C)^4 * e + 2 * K X * d) * (1 + B + A X * Zt r)^2 := by
  obtain ⟨N,hN⟩ := compact_cut h hr ht
  have hsub : Icc r t ⊆ Ico 0 T := fun _ hv => ⟨hr.trans hv.1,hv.2.trans_lt ht⟩
  have hg (v : ℝ) (hv : v ∈ Icc r t) :=
    V_bounds h (hsub hv) (hk v hv) N (hl v hv N) (hN v hv _ (hk v hv)).1
      (hN v hv _ (hk v hv)).2
  have hv (v : ℝ) (hv : v ∈ Icc r t) := zero_lt_one.trans_le (hg v hv).1
  have hi := inverse_sq (Y := V X B N) (Y' := velocityW X N) hrt hr hv
    (fun _ hx => V_deriv h (hsub hx) B N) (fun _ hx => (hg _ hx).2.2.2)
  have hr' := left_mem_Icc.mpr hrt
  have ht' := right_mem_Icc.mpr hrt
  have hx := terminal_estimate he (hv _ ht') (hg _ ht').2.1 hp
  have hK := K_pos X
  have hb := hi.trans (add_le_add hx (mul_le_mul_of_nonneg_left hd (by positivity)))
  have hbound := (hg _ hr').2.2.1
  rw [← div_le_iff₀ (pow_pos ((hv _ hr').trans_le hbound) 2)]
  exact (one_div_le_one_div_of_le (pow_pos (hv _ hr') 2)
    (pow_le_pow_left₀ (hv _ hr').le hbound 2)).trans hb

theorem late_lifespan (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (hb : unbounded T u)
    (hD : ∀ D > 0, TailEnergyBound (Flow.physical T u) T D) :
    let X := Flow.physical T u
    ∃ B ≥ 0, ∀ᶠ d in 𝓝[>] (0:ℝ),
      1 ≤ √(2*K X) * d^(1/2:ℝ) * (1 + B + A X * Z (1/8) u (T-d)) := by
  let X := Flow.physical T u
  have h : X.Valid T := valid hu hT
  obtain ⟨B,hB,hlo⟩ := W_lower h (h.E_pos hb) hD
  obtain ⟨r,hr,hgood⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hlo
  refine ⟨B,hB,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hT,Ioo_mem_nhdsGT (sub_pos.mpr hr)] with d hd hdr
  have hh : T-d ∈ Ico 0 T := ⟨(sub_pos.mpr hd.2).le,sub_lt_self _ hd.1⟩
  let Q := 1 + B + A X * Z (1/8) u (T-d)
  have hi : 1 ≤ 2 * K X * d * Q^2 := by
    have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id'.mpr nhdsWithin_le_nhds
    have ht := (((hid.const_mul (4 * (√X.C)^4)).add_const (2 * K X * d)).mul_const (Q^2))
    rw [mul_zero,zero_add] at ht
    apply ge_of_tendsto_of_frequently ht
    refine ((universal_eighth_peaks hu hT hb).and_eventually
      (eventually_mem_set.mpr (Ioo_mem_nhdsGT hd.1))).mono ?_
    rintro e ⟨hp,he⟩
    have hst : T-d ≤ T-e := sub_le_sub_left he.2.le _
    have ht' : T-e < T := sub_lt_self _ he.1
    have hsub : Icc (T-d) (T-e) ⊆ Ico 0 T :=
      fun _ hv => ⟨hh.1.trans hv.1,hv.2.trans_lt ht'⟩
    have hsub' : Icc (T-d) (T-e) ⊆ Ioo r T :=
      fun _ hv => ⟨(show r < T-d by linarith only [hdr.2]).trans_le hv.1,hv.2.trans_lt ht'⟩
    exact interval_lifespan h hh.1 ht' hst (by linarith only [ht']) he.1 (Z (1/8) u)
      (fun _ hv => control hu (hsub hv))
      (fun _ hv => hgood (hsub' hv) _ (control hu (hsub hv))) hp.le
  have hQ : 0 ≤ Q := by
    have hA := A_pos h (h.E_pos hb)
    have hz := (control hu hh).nonneg
    unfold Q
    positivity
  have hK := K_pos X
  have hd' := hd.1
  change 1 ≤ √(2*K X) * d^(1/2:ℝ) * Q
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
  rw [one_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity),Quartic.half_mul hd']
  exact hi

#print axioms interval_lifespan
#print axioms late_lifespan

end Kirchhoff.Sharp.Prefix
