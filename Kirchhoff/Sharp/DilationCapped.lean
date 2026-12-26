module

public import Kirchhoff.Sharp.DilationTail

@[expose] public section

/-!
# Peaks below a frequent integral ceiling

Starting at a time when the normalized integral is bounded, follow the
solution until the integral first reaches a larger threshold. The time
when the inverse frequency grows by a fixed factor is late enough.
A mean value estimate supplies a peak inside this interval, with the
integral still controlled at that same peak.
-/

noncomputable section
namespace Kirchhoff.Sharp.Dilation

open Real Set Filter Necessary
open scoped Topology

variable {Y : Flow} {T B R : ℝ}

private theorem peak_below (hv : Y.Valid T) {g h L : ℝ}
    (hg : 0 < g) (hgh : g < h) (hh : h < T) (hL : 0 < L)
    (hf : Y.F (T-h) < h*L) (hg' : 2*(h*L) ≤ Y.F (T-g)) :
    ∃ v ∈ Ioo g h, Y.F (T-v) ≤ 2*(h*L) ∧ L < Y.M2 (T-v) := by
  have h₀ := sub_pos.mpr hh
  have h₁ := sub_lt_sub_left hgh T
  have h₂ := sub_lt_self T hg
  have hpos := mul_pos (hg.trans hgh) hL
  have hlow : Y.F (T-h) < 2*(h*L) := by linarith only [hf,hpos]
  have hi : Icc (T-h) (T-g) ⊆ Ico 0 T :=
    fun _ ht => ⟨h₀.le.trans ht.1,ht.2.trans_lt h₂⟩
  have hd (t) (ht : t ∈ Icc (T-h) (T-g)) : HasDerivAt Y.F (Y.M2 t) t :=
    (hv.F_deriv (hi ht)).hasDerivAt (Ici_mem_nhds (h₀.trans_le ht.1))
  obtain ⟨z,hz,hF⟩ := intermediate_value_Icc h₁.le
    (show ContinuousOn Y.F (Icc (T-h) (T-g)) from fun t ht =>
      (hd t ht).continuousAt.continuousWithinAt) ⟨hlow.le,hg'⟩
  have hz' : T-h < z := lt_of_le_of_ne hz.1 fun he =>
    hlow.ne ((congrArg Y.F he).trans hF)
  have hs : Icc (T-h) z ⊆ Icc (T-h) (T-g) := fun _ ht => ⟨ht.1,ht.2.trans hz.2⟩
  obtain ⟨w,hw,he⟩ := exists_hasDerivAt_eq_slope Y.F Y.M2 hz'
    (fun t ht => (hd t (hs ht)).continuousAt.continuousWithinAt)
    (fun t ht => hd t (hs (Ioo_subset_Icc_self ht)))
  refine ⟨T-w,⟨by linarith only [hw.2,hz.2],by linarith only [hw.1]⟩,?_⟩
  rw [sub_sub_cancel]
  refine ⟨(hv.F_mono (hi (hs (Ioo_subset_Icc_self hw))) (hi hz) hw.2.le).trans_eq hF,?_⟩
  rw [he,lt_div_iff₀ (sub_pos.mpr hz')]
  have hz₀ : z - (T-h) ≤ h := by linarith only [hz.2,hg]
  linarith only [hf,hF,mul_le_mul_of_nonneg_left hz₀ hL.le]

namespace Upper

variable {φ : ℝ → ℝ} {b D X : ℝ} (H : Upper φ b D X)
include H

private theorem tail_order : ∃ C > 0, ∀ x ≥ X, ∀ y ≥ x,
    continuousTail φ x * x ≤ C * (continuousTail φ y * y) := by
  obtain ⟨C,hC,ht⟩ := H.tail
  refine ⟨C,hC,?_⟩
  intro x hx y hy
  have hx₀ := H.start.trans_le hx
  have hy₀ := hx₀.trans_le hy
  calc
    _ ≤ C * (φ x / x) * x := mul_le_mul_of_nonneg_right (ht x hx).2.2 hx₀.le
    _ = C * φ x := by rw [mul_assoc,div_mul_cancel₀ _ hx₀.ne']
    _ ≤ C * φ y := mul_le_mul_of_nonneg_left (H.mono hx (hx.trans hy) hy) hC.le
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((div_le_iff₀ hy₀).mp (ht y (hx.trans hy)).2.1) hC.le

theorem capped_peaks (hv : Y.Valid T) (hB : 0 < B) (hR : 0 < R)
    (hi : ∀ᶠ h in 𝓝[>] (0:ℝ), B * (h * tailInverse φ X h ^ 2) < Y.F (T-h))
    (hu : ∃ᶠ h in 𝓝[>] (0:ℝ), Y.F (T-h) < R * (h * tailInverse φ X h ^ 2)) :
    ∃ c > 0, ∃ C > 0, ∃ᶠ h in 𝓝[>] (0:ℝ),
      Y.F (T-h) ≤ C * (h * tailInverse φ X h ^ 2) ∧
      c * tailInverse φ X h ^ 2 < Y.M2 (T-h) := by
  obtain ⟨A,hA,ha⟩ := H.tail_order
  let K := 1 + 2*R*A/B
  have hK : 1 < K := lt_add_of_pos_right _ (by positivity)
  have hK₀ := zero_lt_one.trans hK
  have hK' : 2*R*A ≤ B*K := by
    unfold K
    rw [mul_add,mul_one,mul_div_cancel₀ _ hB.ne']
    exact le_add_of_nonneg_left hB.le
  refine ⟨R/K^2,by positivity,2*R*A,by positivity,?_⟩
  rw [frequently_iff_forall_eventually_exists_and]
  intro P hP
  obtain ⟨δ,hδ,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hi.and hP)
  obtain ⟨h,hh,h₀,h₁,h₂⟩ := (hu.and_eventually
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hδ)).and
      ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hv.positive)).and
        (eventually_mem_set.mpr (Ioc_mem_nhdsGT (H.tail_positive le_rfl)))))).exists
  let N := tailInverse φ X h
  obtain ⟨hN,hNe⟩ := H.tail_solve h₂
  have hN₀ : 0 < N := H.start.trans_le hN
  have hKN : N < K*N := lt_mul_of_one_lt_left hN₀ hK
  have hXK := hN.trans hKN.le
  let g := continuousTail φ (K*N)
  have hg : 0 < g := H.tail_positive hXK
  have hgh : g < h := (H.tail_strict hN hXK hKN).trans_eq hNe
  have hIg := (hsub (show g ∈ Ioo 0 δ from ⟨hg,hgh.trans h₀.2⟩)).1
  have hg' : 2*(h*(R*N^2)) ≤ Y.F (T-g) := by
    apply le_trans _ hIg.le
    have hgn : tailInverse φ X g = K*N := H.tail_unique hXK
    rw [hgn]
    have ho : h*N ≤ A * (g*(K*N)) := by
      simpa only [N,g,hNe] using ha N hN _ hKN.le
    calc
      _ = (2*R*N) * (h*N) := by ring
      _ ≤ (2*R*N) * (A * (g*(K*N))) :=
        mul_le_mul_of_nonneg_left ho (by positivity)
      _ = (2*R*A) * (N*(g*(K*N))) := by ring
      _ ≤ (B*K) * (N*(g*(K*N))) := mul_le_mul_of_nonneg_right hK' (by positivity)
      _ = _ := by ring
  obtain ⟨v,hv',hCap,hMass⟩ := peak_below hv hg hgh h₁.2
    (by positivity : 0 < R*N^2) (hh.trans_eq (by unfold N; ring)) hg'
  have hv₀ := hg.trans hv'.1
  obtain ⟨hy,hy'⟩ := H.tail_solve (show v ∈ Ioc 0 (continuousTail φ X) from
    ⟨hv₀,hv'.2.le.trans h₂.2⟩)
  let y := tailInverse φ X v
  have hNy : N ≤ y := by
    by_contra! hlt
    have hlt' := H.tail_strict hy hN hlt
    rw [hNe,hy'] at hlt'
    exact hv'.2.not_ge hlt'.le
  have hyK : y ≤ K*N := by
    by_contra! hlt
    have hlt' : v < g := hy'.symm.trans_lt (H.tail_strict hXK hy hlt)
    exact hlt'.not_ge hv'.1.le
  refine ⟨v,⟨hCap.trans ?_,lt_of_le_of_lt ?_ hMass⟩,
    (hsub (show v ∈ Ioo 0 δ from ⟨hv₀,hv'.2.trans h₀.2⟩)).2⟩
  · have ho : h*N ≤ A * (v*y) := by simpa only [N,y,hNe,hy'] using ha N hN y hNy
    calc
      _ = 2*R * ((h*N)*N) := by ring
      _ ≤ 2*R * (A*(v*y)*y) := mul_le_mul_of_nonneg_left
        (mul_le_mul ho hNy hN₀.le (by have := H.start.trans_le hy; unfold y; positivity))
        (by positivity)
      _ = _ := by unfold y; ring
  · calc
      _ ≤ R/K^2 * (K*N)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (H.start.trans_le hy).le hyK _) (by positivity)
      _ = _ := by field_simp

end Upper

#print axioms Upper.capped_peaks

end Kirchhoff.Sharp.Dilation
