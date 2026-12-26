module

public import Kirchhoff.Sharp.DilationTail
public import Kirchhoff.Sharp.IntegralPeak

@[expose] public section

/-!
# Fractional weights on the active range

If the product of the local clock and a power of frequency is
nondecreasing at one fixed dilation, it has a uniform lower bound
throughout the region above a fixed fraction of the inverse scale.
-/

noncomputable section
namespace Kirchhoff.Sharp.Dilation.Upper

open Real Set Filter Necessary
open scoped Topology

variable {φ : ℝ → ℝ} {b D X x y α ε : ℝ} (H : Upper φ b D X)
include H

private theorem order_bound (hα : 0 ≤ α)
    (hl : ∀ u ≥ X, b * φ u ≤ b^α * φ (b*u)) (hx : X ≤ x) (hy : x ≤ y) :
    φ x / x * x^α ≤ b * (φ y / y * y^α) := by
  have hb := zero_lt_one.trans H.base
  have hx₀ := H.start.trans_le hx
  have hy₀ := hx₀.trans_le hy
  have hxy := hx.trans hy
  let R (u : ℝ) := φ u / u * u^α
  have hgrid (k : ℕ) : R x ≤ R (b^k*x) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',mul_assoc]
      apply ih.trans
      let u := b^k*x
      have hu : X ≤ u := hx.trans (le_mul_of_one_le_left hx₀.le (one_le_pow₀ H.base.le))
      have hu₀ := H.start.trans_le hu
      apply le_of_mul_le_mul_right _ (mul_pos hb hu₀)
      calc
        _ = (b*φ u)*u^α := by change R u * (b*u) = _; unfold R; field_simp
        _ ≤ (b^α * φ (b*u)) * u^α :=
          mul_le_mul_of_nonneg_right (hl u hu) (by positivity)
        _ = R (b*u) * (b*u) := by unfold R; rw [Real.mul_rpow hb.le hu₀.le]; field_simp
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near ((one_le_div hx₀).mpr hy) H.base
  let u := b^k*x
  have hu : X ≤ u := hx.trans (le_mul_of_one_le_left hx₀.le (one_le_pow₀ H.base.le))
  have hu₀ := H.start.trans_le hu
  have hφ := H.positive hu
  have hφ' := H.positive hxy
  have hl₀ : u ≤ y := (le_div_iff₀ hx₀).mp hk
  have hu' : y ≤ b*u := by
    unfold u
    rw [← mul_assoc, ← pow_succ']
    exact ((div_lt_iff₀ hx₀).mp hk').le
  apply (hgrid k).trans
  apply le_of_mul_le_mul_right _ hy₀
  calc
    _ ≤ R u * (b*u) := mul_le_mul_of_nonneg_left hu' (by unfold R; positivity)
    _ = b * (φ u * u^α) := by unfold R; field_simp
    _ ≤ b * (φ y * y^α) := mul_le_mul_of_nonneg_left
      (mul_le_mul (H.mono hu hxy hl₀) (Real.rpow_le_rpow hu₀.le hl₀ hα)
        (by positivity) hφ'.le) hb.le
    _ = _ := by field_simp

theorem moment_floor (hα : 0 ≤ α) (hl : ∀ u ≥ X, b * φ u ≤ b^α * φ (b*u))
    (hε : 0 < ε) :
    ∃ c > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ≥ ε * tailInverse φ X h,
      c * (h * tailInverse φ X h ^ α) ≤ φ x / x * x^α := by
  obtain ⟨C,hC,ht⟩ := H.tail
  obtain ⟨A,hA,hs⟩ := H.separation zero_lt_one
  let Y := max A ε⁻¹
  have hY := le_max_left A ε⁻¹
  have hY₀ : 0 < Y := zero_lt_one.trans_le (hA.trans hY)
  have hb := zero_lt_one.trans H.base
  refine ⟨(C * Y^α * b)⁻¹,by positivity,?_⟩
  filter_upwards [Ioc_mem_nhdsGT (H.tail_positive le_rfl),
    H.tail_diverges.eventually (eventually_ge_atTop (X*Y))] with h hh hk x hx
  let z := tailInverse φ X h / Y
  have hz : X ≤ z := (le_div_iff₀ hY₀).mpr hk
  have hz₀ := H.start.trans_le hz
  have he : Y*z = tailInverse φ X h := mul_div_cancel₀ _ hY₀.ne'
  have hzy := (mul_le_mul_of_nonneg_right hY hz₀.le).trans_eq he
  have hzx : z ≤ x := by
    apply le_trans _ hx
    rw [← he,← mul_assoc]
    exact le_mul_of_one_le_left hz₀.le ((inv_le_iff_one_le_mul₀' hε).mp (le_max_right A ε⁻¹))
  obtain ⟨h₁,h₂⟩ := H.tail_solve hh
  have h₃ : h ≤ C * (φ z / z) := by
    have h₄ := hs z hz _ hzy
    rw [one_mul] at h₄
    exact (h₂.symm.trans_le (ht _ h₁).2.2).trans (mul_le_mul_of_nonneg_left h₄.le hC.le)
  rw [inv_mul_le_iff₀ (by positivity : 0 < C * Y^α * b)]
  calc
    _ ≤ C * (φ z / z) * tailInverse φ X h ^ α :=
      mul_le_mul_of_nonneg_right h₃ (Real.rpow_pos_of_pos (H.start.trans_le h₁) _).le
    _ = C * Y^α * (φ z / z * z^α) := by rw [← he,Real.mul_rpow hY₀.le hz₀.le]; ring
    _ ≤ C * Y^α * (b * (φ x / x * x^α)) :=
      mul_le_mul_of_nonneg_left (H.order_bound hα hl hz hzx) (by positivity)
    _ = _ := by ring

/-- A crude inverse-time bound suffices to locate peaks of the derivative
relative to the accumulated mass. -/
theorem relative_peaks {T : ℝ} {Y : Flow} (hv : Y.Valid T)
    {B : ℝ} (hB : 0 < B)
    (hi : ∀ᶠ h in 𝓝[>] (0:ℝ), B * (h * tailInverse φ X h ^ 2) < Y.F (T-h)) :
    ∃ᶠ h in 𝓝[>] (0:ℝ), (1/2) * Y.F (T-h) < h * Y.M2 (T-h) := by
  have hp := H.initial
  obtain ⟨_,_,ht⟩ := H.tail
  apply relative_mass_frequent (q := 0) hv (show 0 < B * (φ X)^2 by positivity)
    (by norm_num : (1:ℝ)/2 < 1)
  filter_upwards [hi,Ioc_mem_nhdsGT (H.tail_positive le_rfl)] with h hI hh
  obtain ⟨hx,he⟩ := H.tail_solve hh
  have h₀ := H.start.trans_le hx
  have hh₀ := hh.1
  have hle : φ X ≤ h * tailInverse φ X h := by
    exact (H.mono le_rfl hx hx).trans ((div_le_iff₀ h₀).mp ((ht _ hx).2.1.trans_eq he))
  apply le_trans _ hI.le
  rw [profileTime,Real.rpow_zero,mul_one,Real.rpow_neg_one]
  calc
    _ ≤ B * (h * tailInverse φ X h)^2 * h⁻¹ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hle _) hB.le) (by positivity)
    _ = _ := by field_simp

#print axioms moment_floor
#print axioms relative_peaks

end Kirchhoff.Sharp.Dilation.Upper
