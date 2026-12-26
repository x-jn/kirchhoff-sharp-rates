module

public import Kirchhoff.Sharp.InverseBasic

@[expose] public section

/-!
# Inversion of a power-logarithmic remaining time

The clock and the frequency can be discontinuous. All bounds use a
single filter, so they apply throughout each generation. In the proof,
the logarithmic ratio tends to the strictly positive number 1 − γ.
Raising this ratio to any real power therefore costs a fixed factor.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Filter Set
open scoped Topology

variable {α : Type*} {l : Filter α} {X h z : α → ℝ} {γ b p : ℝ}

/-- The positive coefficient of the large logarithm survives bounded
multiplicative errors in the clock. -/
theorem clock_log_ratio (hX : Tendsto X l atTop)
    (hc : Comparable l h (fun t => X t ^ (γ - 1) * log (X t) ^ b)) :
    Tendsto (fun t => log (1 / h t) / log (X t)) l (𝓝 (1 - γ)) := by
  obtain ⟨m, hm, M, hM, he⟩ := hc
  have hlow := (power_log_ratio hX hM (γ - 1) b).neg
  have hupp := (power_log_ratio hX hm (γ - 1) b).neg
  rw [neg_sub] at hlow hupp
  have h₀ := hX.eventually (eventually_gt_atTop 1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp
  · filter_upwards [h₀, he] with t ht het
    have ht' := one_pos.trans ht
    have hlt := log_pos ht
    have hh : 0 < h t := lt_of_lt_of_le (by positivity) het.1
    rw [one_div, Real.log_inv, ← neg_div]
    exact div_le_div_of_nonneg_right (neg_le_neg (log_le_log hh het.2)) hlt.le
  · filter_upwards [h₀, he] with t ht het
    have ht' := one_pos.trans ht
    have hlt := log_pos ht
    rw [one_div, Real.log_inv, ← neg_div]
    exact div_le_div_of_nonneg_right (neg_le_neg (log_le_log (by positivity) het.1)) hlt.le

private theorem cancel_powers (hγ : γ < 1) {x : ℝ} (hx : 1 < x) (b p : ℝ) :
    (x ^ (γ - 1) * log x ^ b) ^ (-p / (1 - γ)) *
      log x ^ (p * b / (1 - γ)) = x ^ p := by
  have hx' := one_pos.trans hx
  have hL := log_pos hx
  have hd := sub_pos.mpr hγ
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hx'.le,
    ← Real.rpow_mul hL.le, mul_assoc, ← Real.rpow_add hL,
    show (γ - 1) * (-p / (1 - γ)) = p by field_simp; ring,
    show b * (-p / (1 - γ)) + p * b / (1 - γ) = 0 by ring,
    Real.rpow_zero, mul_one]

/-- Two-sided inversion for the whole real family of powers. -/
theorem clock_inverse_power (hγ : γ < 1) (hX : Tendsto X l atTop)
    (hc : Comparable l h (fun t => X t ^ (γ - 1) * log (X t) ^ b)) (p : ℝ) :
    Comparable l (fun t => X t ^ p) (fun t => ratePow γ b p (h t)) := by
  have hx := hX.eventually (eventually_gt_atTop 1)
  have hl : ∀ᶠ t in l, 0 < log (X t) := hx.mono fun _ h₁ => log_pos h₁
  have hw : ∀ᶠ t in l, 0 < X t ^ (γ - 1) * log (X t) ^ b := by
    filter_upwards [hx, hl] with t ht ht'
    have h₀ := one_pos.trans ht
    positivity
  have hlog : Comparable l (fun t => log (1 / h t)) (fun t => log (X t)) :=
    Comparable.of_tendsto_div (sub_pos.mpr hγ) hl (clock_log_ratio hX hc)
  have hprod := (hc.rpow hw (-p / (1 - γ))).mul (hlog.rpow hl (p * b / (1 - γ)))
    (hw.mono fun _ ht => (Real.rpow_pos_of_pos ht _).le)
    (hl.mono fun _ ht => (Real.rpow_pos_of_pos ht _).le)
  exact hprod.symm.congr (hx.mono fun _ ht => cancel_powers hγ ht b p) EventuallyEq.rfl

theorem clock_inverse (hγ : γ < 1) (hX : Tendsto X l atTop)
    (hc : Comparable l h (fun t => X t ^ (γ - 1) * log (X t) ^ b)) :
    Comparable l X (fun t => rate γ b (h t)) := by
  simpa only [Real.rpow_one, ratePow, one_mul, rate] using clock_inverse_power hγ hX hc 1

theorem clock_moment (hγ : γ < 1) (hX : Tendsto X l atTop)
    (hc : Comparable l h (fun t => X t ^ (γ - 1) * log (X t) ^ b))
    (hz : Comparable l z (fun t => X t ^ p)) :
    Comparable l z (fun t => ratePow γ b p (h t)) :=
  hz.trans (clock_inverse_power hγ hX hc p)

#print axioms clock_log_ratio
#print axioms clock_inverse_power
#print axioms clock_inverse
#print axioms clock_moment

end Kirchhoff.Sharp
