module

public import Kirchhoff.Sharp.AsymptoticHalfMoment

@[expose] public section

/-!
# Instantaneous peaks for the half-frequency moment

If the normalized half-frequency moment stayed small then the remaining
time times the finite modified energy would decrease. Uniform truncation
on a compact interval would bound the normalized critical moment at its
right endpoint, contradicting the full critical limit.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {T t s : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

namespace Quartic

private theorem pointwise (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (ht : t ∈ Ico 0 T) (F : Finset ℕ) (hd : T-t ≤ 1) :
    let X := Flow.physical T u
    √X.C * ((T-t)^(1/2:ℝ) * Z (1/8) u t) ≤ 1 →
    8 * √X.C ≤ (T-t) * Z (1/4) u t →
    |linear b X F t - X.z t| ≤ 1/8 →
    Z (1/4) u t ≤ √X.C * linear Flow.D X F t + 1/8 →
    linear Flow.D X F t ≤ √X.C * Z (1/4) u t →
    (T-t) * Z (1/4) u t ≤ 2 * √X.C * ((T-t) * modified X F t) + 1 ∧
    modified X F t ≤ 2 * (√X.C * Z (1/4) u t) ∧
    (T-t) * slope X F t ≤ modified X F t := by
  intro X
  have h : X.Valid T := valid hu hT
  have hh := sub_pos.mpr ht.2
  have hC : 1 ≤ √X.C := by simpa using Real.sqrt_le_sqrt h.C_ge
  have hC₀ := zero_lt_one.trans_le hC
  intro hsmall hbig hz hl hr
  have hn : 0 ≤ Z (1/8) u t := by
    have he := half_sum hu ht
    rw [← he.tsum_eq]
    exact tsum_nonneg fun n => mul_nonneg (Real.rpow_pos_of_pos (freq_pos n) _).le
      (X.e_nonneg n _)
  have h₁ := pow_le_pow_left₀
    (by positivity : 0 ≤ √X.C * ((T-t)^(1/2:ℝ) * Z (1/8) u t)) hsmall 2
  rw [mul_pow,mul_pow,half_mul hh,one_pow] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (pair_half hu hT ht F) hh.le
  rw [mul_pow] at h₂
  have hk : 2*(T-t)*bilinear pairAction X F t ≤ 1 := by linarith only [h₁,h₂]
  have hy : 4 ≤ (T-t)*linear Flow.D X F t := by
    apply (mul_le_mul_iff_of_pos_left hC₀).mp
    linarith only [hbig,mul_le_mul_of_nonneg_left hl hh.le,hd,hC]
  obtain ⟨hlo,hhi,hder⟩ := damp_half h ht F hh hd hz hk hy
  refine ⟨?_,hhi.trans (mul_le_mul_of_nonneg_left hr (by norm_num)),hder⟩
  have h₃ := mul_le_mul_of_nonneg_left hlo (mul_pos hh hC₀).le
  linarith only [mul_le_mul_of_nonneg_left hl hh.le,hd,h₃]

private theorem compare (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hs : s ∈ Ico 0 T) (ht : t ∈ Ico 0 T) (hst : s ≤ t) (hd : T-s ≤ 1) :
    let X := Flow.physical T u
    (∀ r ∈ Icc s t, √X.C * ((T-r)^(1/2:ℝ) * Z (1/8) u r) ≤ 1 ∧
      8 * √X.C ≤ (T-r) * Z (1/4) u r) →
    (T-t) * Z (1/4) u t ≤ 2*√X.C * ((T-s) * (2 * (√X.C * Z (1/4) u s))) + 1 := by
  intro X
  have h : X.Valid T := valid hu hT
  intro hp
  obtain ⟨F,hF⟩ := uniform_cut hu hT (by norm_num : (0:ℝ)<1/8) hs ht
  have hsub : Icc s t ⊆ Ico 0 T := fun _ hr => ⟨hs.1.trans hr.1,hr.2.trans_lt ht.2⟩
  have hh (r : ℝ) (hr : r ∈ Icc s t) :=
    pointwise hu hT (hsub hr) F (by linarith only [hd,hr.1])
      (hp r hr).1 (hp r hr).2 (hF r hr).1 (hF r hr).2.1 (hF r hr).2.2
  let W (r : ℝ) := (T-r)*modified X F r
  let W' (r : ℝ) := (T-r)*slope X F r - modified X F r
  have hW (r : ℝ) (hr : r ∈ Icc s t) :
      HasDerivWithinAt W (W' r) (Icc s t) r := by
    apply ((((hasDerivWithinAt_id r (Ici 0)).const_sub T).fun_mul
      (modified_deriv h (hsub hr) F)).mono
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs.1))).congr_deriv
    unfold W'
    simp only [id_eq]
    ring
  have hanti : AntitoneOn W (Icc s t) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (f' := W') (convex_Icc ..)
      (fun _ hr => (hW _ hr).continuousWithinAt)
      (fun _ hr => (hW _ (interior_subset hr)).mono interior_subset)
      (fun _ hr => sub_nonpos.mpr (hh _ (interior_subset hr)).2.2)
  have hs' := left_mem_Icc.mpr hst
  have ht' := right_mem_Icc.mpr hst
  refine (hh _ ht').1.trans (add_le_add ?_ le_rfl)
  exact mul_le_mul_of_nonneg_left ((hanti hs' ht' hst).trans
    (mul_le_mul_of_nonneg_left (hh _ hs').2.1 (sub_nonneg.mpr hs.2.le))) (by positivity)

end Quartic

/-- An explicit lower bound at the eighth power in the Dirichlet scale. -/
theorem universal_eighth_peaks (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hb : unbounded T u) :
    ∃ᶠ d in 𝓝[>] (0:ℝ),
      1 < √(√(1 + 2 * doubledEnergy u 0)) * (d^(1/2:ℝ) * Z (1/8) u (T-d)) := by
  let X := Flow.physical T u
  have himp := universal_critical hu hT hb
  by_contra hn
  obtain ⟨a,ha,hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((not_frequently.mp hn).and (himp.eventually (eventually_ge_atTop (8 * √X.C))))
  obtain ⟨d,hd,hd'⟩ := exists_between (lt_min ha (lt_min hT zero_lt_one))
  obtain ⟨hda,hdT,hd₁⟩ := (show d < a ∧ d < T ∧ d < 1 by
    simpa only [lt_min_iff] using hd')
  let s := T-d
  have hs : s ∈ Ico 0 T := ⟨(sub_pos.mpr hdT).le,sub_lt_self _ hd⟩
  let B := 2*√X.C * ((T-s) * (2 * (√X.C * Z (1/4) u s))) + 1
  obtain ⟨e,he,hbig⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hd)).and
    (himp.eventually (eventually_gt_atTop B))).exists
  have ht : T-e ∈ Ico 0 T := ⟨(sub_pos.mpr (he.2.trans hdT)).le,sub_lt_self _ he.1⟩
  have hst : s ≤ T-e := by unfold s; linarith only [he.2]
  have hsd : T-s ≤ 1 := by unfold s; rw [sub_sub_cancel]; exact hd₁.le
  have hp (r : ℝ) (hr : r ∈ Icc s (T-e)) :
      √X.C * ((T-r)^(1/2:ℝ) * Z (1/8) u r) ≤ 1 ∧
        8 * √X.C ≤ (T-r) * Z (1/4) u r := by
    have hmem : T-r ∈ Ioo 0 a :=
      ⟨sub_pos.mpr (hr.2.trans_lt ht.2),by unfold s at hr; linarith only [hda,hr.1]⟩
    have hh := hsmall hmem
    simp only [mem_ofPred_eq,sub_sub_cancel,not_lt] at hh
    exact hh
  have hle := Quartic.compare hu hT hs ht hst hsd hp
  rw [sub_sub_cancel T e] at hle
  exact hbig.not_ge hle

#print axioms universal_eighth_peaks

end Kirchhoff.Sharp
