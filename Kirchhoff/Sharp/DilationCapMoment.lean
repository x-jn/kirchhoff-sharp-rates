module

public import Kirchhoff.Sharp.DilationCapped
public import Kirchhoff.Sharp.DilationMoment

@[expose] public section

/-!
# All positive fractional orders under a finite lower limit

An upper bound on the normalized integral along any sequence approaching
the endpoint suffices. No lower dilation index is required.
-/

noncomputable section
namespace Kirchhoff.Sharp.Dilation.Upper

open Real Set Filter Necessary
open scoped Topology

variable {φ : ℝ → ℝ} {b D X T r R σ : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}
  (H : Upper φ b D X)
include H

private theorem range_bound (hr : 0 < r) (hR : 0 < R) :
    ∃ L > 0, ∀ y ≥ X, ∀ x : ℝ, r * x * φ x ≤ 2*R * (continuousTail φ y * y^2) →
      x ≤ L*y := by
  obtain ⟨C,hC,ht⟩ := H.tail
  let L := max 1 (2*R*C/r)
  have hL : 1 ≤ L := le_max_left _ _
  refine ⟨L,zero_lt_one.trans_le hL,?_⟩
  intro y hy x hx
  have hy₀ := H.start.trans_le hy
  rcases le_total x y with h | h
  · exact h.trans (le_mul_of_one_le_left hy₀.le hL)
  have hx₀ := hy₀.trans_le h
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right 1 (2*R*C/r)) hy₀.le)
  apply le_of_mul_le_mul_left _ (mul_pos hr (H.positive hy))
  calc
    _ = r*x*φ y := by ring
    _ ≤ r*x*φ x := mul_le_mul_of_nonneg_left (H.mono hy (hy.trans h) h) (by positivity)
    _ ≤ 2*R * (continuousTail φ y * y^2) := hx
    _ ≤ 2*R * (C*(φ y/y) * y^2) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (ht _ hy).2.2 (sq_nonneg _)) (by positivity)
    _ = _ := by field_simp

theorem necessary_moment_of_finite_liminf
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (hr : 0 < r)
    (hw : Data φ r u₀ u₁) (hb : unbounded T u) (hR : 0 < R)
    (hi : ∃ᶠ h in 𝓝[>] (0:ℝ), I T u h < R * (h * tailInverse φ X h ^ 2))
    (hσ : 0 < σ) :
    ∃ C > 0, ∃ᶠ h in 𝓝[>] (0:ℝ), C * tailInverse φ X h ^ (4*σ) < Z σ u (T-h) := by
  let Y := Flow.physical T u
  have hv : Y.Valid T := valid hu hT
  have hE := hv.E_pos hb
  obtain ⟨B,hB,hl⟩ := (H.necessary_exact hu hT hr hw hb).1
  obtain ⟨q,hq,Q,hQ,hp⟩ := H.capped_peaks hv hB hR hl hi
  obtain ⟨L,hL,hrange⟩ := H.range_bound hr hQ
  obtain ⟨A,_,hcut⟩ := moment_split hv ((hw.modal hu).half (fourth_moment hu hv.zero))
  let ε := √(q/(4*Y.E))
  have hε : 0 < ε := by unfold ε; positivity
  have he : Y.E*ε^2 = q/4 := by
    unfold ε
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have ht := (geometric_clock hu hT hr hw hb H.initial H.mono H.base).1
  have hm : Tendsto (fun h => q/4 * tailInverse φ X h ^ 2) (𝓝[>] (0:ℝ)) atTop :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp H.tail_diverges).const_mul_atTop
      (by positivity)
  refine ⟨q*ε^(4*σ)/(4*L^2),by positivity,?_⟩
  apply hp.mp
  filter_upwards [ht.eventually (eventually_ge_atTop |Y.b 0|),
    hm.eventually (eventually_ge_atTop A),Ioc_mem_nhdsGT (H.tail_positive le_rfl),
    Ioo_mem_nhdsGT hT] with h hf ha hs hh hpeak
  change |Y.b 0| ≤ Y.F (T-h) at hf
  obtain ⟨hN,hNe⟩ := H.tail_solve hs
  have hN₀ := H.start.trans_le hN
  let N := tailInverse φ X h
  have htime : T-h ∈ Ico 0 T := ⟨(sub_pos.mpr hh.2).le,sub_lt_self _ hh.1⟩
  have hsum := (physical_moment hu htime σ (smooth_moment hu htime _)).2.2
  let U := (L*N)^2 / (ε*N)^(4*σ)
  have hU : 0 ≤ U := by unfold U N; positivity
  have hsmall (x : ℝ) (hx : ε*N ≤ x) (hx₀ : 0 < x)
      (hv' : r*x*φ x ≤ |Y.b 0| + Y.F (T-h)) : x^2 ≤ U * x^(4*σ) := by
    have hx' : x ≤ L*N := by
      apply hrange N hN
      rw [show continuousTail φ N = h from hNe]
      exact hv'.trans (by unfold N; linarith only [hf,hpeak.1])
    apply (pow_le_pow_left₀ hx₀.le hx' 2).trans
    unfold U
    have hεN : 0 < ε*N := mul_pos hε hN₀
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < (ε*N)^(4*σ))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hεN.le hx (by positivity)) (sq_nonneg _)
  have hu' := hcut _ _ _ _ _ htime hU hsum hsmall
  by_contra! hZ
  have h₁ : Y.E * (ε*N)^2 = q/4 * N^2 := by rw [mul_pow,← mul_assoc,he]
  have h₂ : U * Z σ u (T-h) ≤ q/4 * N^2 := by
    apply (mul_le_mul_of_nonneg_left hZ hU).trans_eq
    unfold U N
    rw [Real.mul_rpow hε.le hN₀.le]
    field_simp
  change Y.M2 (T-h) ≤ Y.E * (ε*N)^2 + U * Z σ u (T-h) + A at hu'
  change A ≤ q/4*N^2 at ha
  have h₃ : q*N^2 < Y.M2 (T-h) := hpeak.2
  have h₄ : 0 < q * N^2 := mul_pos hq (sq_pos_of_pos hN₀)
  linarith only [ha,hu',h₁,h₂,h₃,h₄]

#print axioms necessary_moment_of_finite_liminf

end Kirchhoff.Sharp.Dilation.Upper
