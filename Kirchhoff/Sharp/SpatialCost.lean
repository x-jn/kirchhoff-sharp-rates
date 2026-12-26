module

public import Kirchhoff.Sharp.SpatialDecay
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

@[expose] public section

/-!
# Exact conversion of derivative constants and spectral radii

The even derivative estimates give a full hyperbolic cosine series
after raising to the reciprocal Gevrey order. Its geometric majorant
allows any strictly smaller radius. This sharpens the single-order
optimization and avoids a factorial asymptotic.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set

/-- Spatial estimates at the specified scale R, corresponding to the
derivative constant A = (s/R)^s. -/
def SpatialScale (s R : ℝ) (f : ℝ → ℝ) : Prop :=
  SpatialGevrey s f ∧ ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) x, x ∈ Icc 0 π →
    |iteratedDerivWithin k f (Icc 0 π) x| ≤ C * ((s/R)^s)^k * (k.factorial:ℝ)^s

namespace Spatial

variable {s q R D x w : ℝ} {f : ℝ → ℝ}

theorem cosh_bound (hs : 0 < s) (hq : 0 < q) (hR : q < R) (hD : 0 < D)
    (hx : 0 < x) (hw : 0 ≤ w)
    (h : ∀ j : ℕ, x^(2*j) * w ≤ D * ((s/R)^s)^(2*j) * ((2*j).factorial:ℝ)^s) :
    exp (q * x^(1/s:ℝ)) * w ≤ (2 * (D^(1/s:ℝ) * (1 - (q/R)^2)⁻¹))^s := by
  have hR' := hq.trans hR
  have hr : (q/R)^2 < 1 :=
    pow_lt_one₀ (by positivity) ((div_lt_one hR').mpr hR) (by decide)
  let y := q/s * x^(1/s:ℝ)
  have ht (j : ℕ) : w^(1/s:ℝ) * (y^(2*j) / ((2*j).factorial:ℝ)) ≤
      D^(1/s:ℝ) * ((q/R)^2)^j := by
    have hh := Real.rpow_le_rpow (by positivity) (h j) (by positivity : 0 ≤ 1/s)
    rw [Real.mul_rpow (by positivity) hw, ← Real.rpow_pow_comm hx.le,
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hD.le (by positivity), ← Real.rpow_pow_comm (by positivity)] at hh
    simp only [one_div, Real.rpow_rpow_inv (by positivity : 0 ≤ s/R) hs.ne',
      Real.rpow_rpow_inv (by positivity : 0 ≤ ((2*j).factorial:ℝ)) hs.ne'] at hh
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < ((2*j).factorial:ℝ)), ← pow_mul]
    calc
      _ = (q/s)^(2*j) * ((x^(1/s:ℝ))^(2*j) * w^(1/s:ℝ)) := by
        unfold y
        rw [mul_pow]
        ring
      _ ≤ (q/s)^(2*j) * (D^(1/s:ℝ) * (s/R)^(2*j) * ((2*j).factorial:ℝ)) := by
        simp only [one_div]
        exact mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by
        rw [show q/R = q/s * (s/R) by field_simp, mul_pow]
        ring
  have hl := (Real.hasSum_cosh y).mul_left (w^(1/s:ℝ))
  have hu := (hasSum_geometric_of_lt_one (sq_nonneg _) hr).mul_left (D^(1/s:ℝ))
  have hsum : w^(1/s:ℝ) * cosh y ≤ D^(1/s:ℝ) * (1 - (q/R)^2)⁻¹ := by
    rw [← hl.tsum_eq, ← hu.tsum_eq]
    exact hl.summable.tsum_le_tsum ht hu.summable
  have hexp : exp y * w^(1/s:ℝ) ≤ 2 * (D^(1/s:ℝ) * (1 - (q/R)^2)⁻¹) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hsum zero_lt_two.le)
    rw [Real.cosh_eq]
    linarith only [mul_nonneg (exp_pos (-y)).le (Real.rpow_nonneg hw (1/s:ℝ))]
  have hp := Real.rpow_le_rpow (by positivity) hexp hs.le
  rw [Real.mul_rpow (exp_pos _).le (by positivity), ← Real.exp_mul,
    show y*s = q*x^(1/s:ℝ) by unfold y; field_simp, one_div,
    Real.rpow_inv_rpow hw hs.ne'] at hp
  simpa only [one_div] using hp

/-- A pointwise spectral estimate gives the precise spatial scale at
every strictly smaller radius. -/
theorem Decay.moments_scale (h : Decay s R f) (hs : 0 < s) (hq : 0 < q) (hR : q < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
      (∑' n, freq n^k * |coeff f n|) ≤ C * ((s/q)^s)^k * (k.factorial:ℝ)^s := by
  obtain ⟨D,hD,he⟩ := h.pointwise
  obtain ⟨_,_,_,_,hm⟩ := h.moments hs (hq.trans hR)
  let E := fun n => exp (-((R-q) * freq n^(1/s:ℝ)))
  have hE : Summable E := by
    simpa only [pow_zero, one_mul, E] using summable_tail hs (sub_pos.mpr hR) 0
  let C := |D * ∑' n, E n| + 1
  refine ⟨C,by unfold C; positivity,fun k => ?_⟩
  let B := ((s/q)^s)^k * (k.factorial:ℝ)^s
  have hB : 0 ≤ B := by unfold B; positivity
  have hb (n : ℕ) : freq n^k * |coeff f n| ≤ D * B * E n := by
    let z := freq n^(1/s:ℝ)
    apply (mul_le_mul (moment_le hs hq (freq_pos n) k)
      (he n) (abs_nonneg _) (by positivity)).trans_eq
    change B * exp (q*z) * (D * exp (-(R*z))) = D * B * exp (-((R-q)*z))
    rw [show -((R-q)*z) = q*z + -(R*z) by ring, exp_add]
    ring
  apply ((hm k).1.tsum_le_tsum hb (hE.mul_left (D*B))).trans
  rw [tsum_mul_left, mul_right_comm, mul_assoc C]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) hB

#print axioms cosh_bound
#print axioms Decay.moments_scale

end Spatial
end Kirchhoff.Sharp
