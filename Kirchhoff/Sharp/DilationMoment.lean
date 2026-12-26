module

public import Kirchhoff.Sharp.DilationExact
public import Kirchhoff.Sharp.DilationFraction
public import Kirchhoff.Sharp.IntegralMomentSplit
public import Kirchhoff.Sharp.AsymptoticSmooth

@[expose] public section

/-!
# Universal fractional moment peaks for dilation-controlled weights

The extra hypothesis concerns the order of the moment. It holds if
a lower dilation factor times the corresponding power of b is at least b.
In particular every order at least one quarter is covered.
-/

noncomputable section
namespace Kirchhoff.Sharp.Dilation

open Real Filter Set Necessary
open scoped Topology

private theorem middle {x r c h N α F v : ℝ} (hx : 0 < x) (hr : 0 < r)
    (hc : 0 < c) (hh : 0 < h) (hN : 0 < N)
    (hx' : c * (h * N^α) ≤ v / x * x^α) (hv : r*x*v ≤ 2*F) :
    x^2 ≤ 2*F / (r*c*(h*N^α)) * x^α := by
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < r*c*(h*N^α))]
  calc
    _ = (r*x^2) * (c*(h*N^α)) := by ring
    _ ≤ (r*x^2) * (v/x*x^α) := mul_le_mul_of_nonneg_left hx' (by positivity)
    _ = r*x*v*x^α := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hv (by positivity)

private theorem fraction {E A B ε r c h N α F M Z : ℝ} (hA : 0 ≤ A)
    (hr : 0 < r) (hc : 0 < c) (hh : 0 < h) (hh' : h < 1) (hN : 0 < N)
    (hε : E*ε^2 = B/8) (hB : B * (h*N^2) < F) (hF : 8*A ≤ F)
    (hm : (1/2)*F < h*M)
    (hu : M ≤ E * (ε*N)^2 + 2*F / (r*c*(h*N^α)) * Z + A) :
    r*c/8 * N^α < Z := by
  have hF₀ : 0 ≤ F := (show 0 ≤ 8*A by positivity).trans hF
  have h₁ : h * (E * (ε*N)^2) < F/8 := by
    rw [mul_pow,← mul_assoc E,hε]
    linarith only [hB]
  have h₂ : h*A ≤ F/8 := by
    linarith only [hF,mul_le_of_le_one_left hA hh'.le]
  by_contra! hZ
  have h₃ : h * (2*F / (r*c*(h*N^α)) * Z) ≤ F/4 := by
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZ
      (by positivity : 0 ≤ 2*F / (r*c*(h*N^α)))) hh.le).trans_eq
    field_simp
    ring
  linarith only [hm,h₁,h₂,h₃,mul_le_mul_of_nonneg_left hu hh.le]

variable {φ : ℝ → ℝ} {b p D X T r σ : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

/-- For the indicated orders the sharp scale must be reached arbitrarily
near the endpoint for any wave with unbounded M and data at positive radius. -/
theorem Upper.necessary_moment (H : Upper φ b D X)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (hr : 0 < r)
    (hw : Data φ r u₀ u₁) (hb : unbounded T u)
    (hσ : 0 < σ) (hl : ∀ x ≥ X, b * φ x ≤ b^(4*σ) * φ (b*x)) :
    ∃ C > 0, ∃ᶠ h in 𝓝[>] (0:ℝ), C * tailInverse φ X h ^ (4*σ) < Z σ u (T-h) := by
  let Y := Flow.physical T u
  have hv : Y.Valid T := valid hu hT
  have hE := hv.E_pos hb
  obtain ⟨B,hB,hi⟩ := (H.necessary_exact hu hT hr hw hb).1
  let ε := √(B/(8*Y.E))
  have hε : 0 < ε := by unfold ε; positivity
  have he : Y.E*ε^2 = B/8 := by
    unfold ε
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  obtain ⟨c,hc,hfloor⟩ := H.moment_floor (by positivity : 0 ≤ 4*σ) hl hε
  obtain ⟨A,hA,hcut⟩ := moment_split hv ((hw.modal hu).half (fourth_moment hu hv.zero))
  have hpk := H.relative_peaks hv hB hi
  have ht := (geometric_clock hu hT hr hw hb H.initial H.mono H.base).1
  refine ⟨r*c/8,by positivity,?_⟩
  apply hpk.mp
  filter_upwards [hi,hfloor,H.tail_diverges.eventually (eventually_gt_atTop 0),
    ht.eventually (eventually_ge_atTop (8*A)),ht.eventually (eventually_ge_atTop |Y.b 0|),
    Ioo_mem_nhdsGT hT,Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)]
    with h hI hfloor' hN hF hF' hh hh' hpeak
  have htime : T-h ∈ Ico 0 T := ⟨(sub_pos.mpr hh.2).le,sub_lt_self _ hh.1⟩
  have hsum := (physical_moment hu htime σ (smooth_moment hu htime _)).2.2
  change B * (h * tailInverse φ X h ^ 2) < Y.F (T-h) at hI
  change 8*A ≤ Y.F (T-h) at hF
  change |Y.b 0| ≤ Y.F (T-h) at hF'
  have hF₀ : 0 ≤ Y.F (T-h) := (abs_nonneg _).trans hF'
  have hh₀ := hh.1
  apply fraction hA hr hc hh.1 hh'.2 hN he hI hF hpeak
  refine hcut _ _ _ _ _ htime (by positivity) hsum ?_
  intro x hx hx₀ hv'
  exact middle hx₀ hr hc hh.1 hN (hfloor' x hx) (hv'.trans (by linarith only [hF']))

theorem Upper.necessary_moment_of_ratio (H : Upper φ b D X)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (hr : 0 < r)
    (hw : Data φ r u₀ u₁) (hb : unbounded T u)
    (hσ : 0 < σ) (hp : ∀ x ≥ X, p * φ x ≤ φ (b*x)) (hα : b ≤ b^(4*σ) * p) :
    ∃ C > 0, ∃ᶠ h in 𝓝[>] (0:ℝ), C * tailInverse φ X h ^ (4*σ) < Z σ u (T-h) := by
  apply H.necessary_moment hu hT hr hw hb hσ
  intro x hx
  have hb₀ := zero_lt_one.trans H.base
  apply (mul_le_mul_of_nonneg_right hα (H.positive hx).le).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hp x hx) (by positivity)

theorem Upper.necessary_moment_quarter (H : Upper φ b D X)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (hr : 0 < r)
    (hw : Data φ r u₀ u₁) (hb : unbounded T u) (hσ : 1/4 ≤ σ) :
    ∃ C > 0, ∃ᶠ h in 𝓝[>] (0:ℝ), C * tailInverse φ X h ^ (4*σ) < Z σ u (T-h) := by
  apply H.necessary_moment hu hT hr hw hb (by linarith)
  intro x hx
  have hpow : b ≤ b^(4*σ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le H.base.le
      (by linarith : 1 ≤ 4*σ)
  have hbx := le_mul_of_one_le_left (H.start.trans_le hx).le H.base.le
  exact mul_le_mul hpow (H.mono hx (hx.trans hbx) hbx) (H.positive hx).le
    ((zero_lt_one.trans H.base).le.trans hpow)

#print axioms Upper.necessary_moment
#print axioms Upper.necessary_moment_quarter
#print axioms Upper.necessary_moment_of_ratio

end Kirchhoff.Sharp.Dilation
