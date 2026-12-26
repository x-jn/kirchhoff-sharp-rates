module

public import Kirchhoff.Sharp.WeakTraceCenter

@[expose] public section

/-!
# The quantitative relation between a terminal radius and the defect

Here m denotes the escaping mass, L the reference stiffness and mL
the lost energy. The substitution removes the slope and exposes the
power of the defect.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real

variable {γ B m L P r : ℝ}

private theorem balance_power (hB : 0 < B) (hm : 0 < m) (γ : ℝ) :
    (B/√m)^(1-γ) * m = B^(1-γ) * m^((1+γ)/2) := by
  calc
    _ = B^(1-γ) * (m / (√m)^(1-γ)) := by
      rw [Real.div_rpow hB.le (sqrt_nonneg _)]
      ring
    _ = _ := by
      congr 1
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul hm.le,
        show (1+γ)/2 = 1 - (1/2)*(1-γ) by ring,Real.rpow_sub hm,Real.rpow_one]

theorem slope_radius_balance (hγ : 0 < γ) (hB : 0 < B) (hm : 0 < m)
    (hL : 1 ≤ L) (hP : 0 < P) (hr : 0 ≤ r)
    (hw : r ≤ (m / (2 * √L)) / (2 * ((B/√m)^(γ-1) * P))) :
    4*r*P*L^(1+γ/2) ≤ B^(1-γ) * (m*L)^((1+γ)/2) ∧
      (4*r*P / B^(1-γ))^(2/(1+γ)) ≤ m*L := by
  have hL₀ := zero_lt_one.trans_le hL
  have hθ : 0 < (1+γ)/2 := by positivity
  have hω := (le_div_iff₀ (by positivity : 0 < 2*((B/√m)^(γ-1) * P))).mp hw
  have hx := (le_div_iff₀ (by positivity : 0 < 2*√L)).mp hω
  rw [show γ-1 = -(1-γ) by ring,Real.rpow_neg (by positivity : 0 ≤ B/√m)] at hx
  have he : 4*r*P*√L / (B/√m)^(1-γ) ≤ m := by
    convert hx using 1
    ring
  have hbase := (div_le_iff₀ (by positivity : 0 < (B/√m)^(1-γ))).mp he
  rw [mul_comm m, balance_power hB hm] at hbase
  have hh : 4*r*P*L^(1+γ/2) ≤ B^(1-γ) * (m*L)^((1+γ)/2) := by
    have hv := mul_le_mul_of_nonneg_right hbase (Real.rpow_nonneg hL₀.le ((1+γ)/2))
    rw [mul_assoc (4*r*P),Real.sqrt_eq_rpow,← Real.rpow_add hL₀,
      show 1 / 2 + (1+γ)/2 = 1+γ/2 by ring, mul_assoc (B ^ (1-γ)),
      ← Real.mul_rpow hm.le hL₀.le] at hv
    exact hv
  refine ⟨hh,?_⟩
  have hr' : 0 ≤ 4*r*P := by positivity
  have hk := le_mul_of_one_le_right hr' (Real.one_le_rpow hL (by positivity : 0 ≤ 1+γ/2))
  have hs := (div_le_iff₀' (by positivity : 0 < B^(1-γ))).mpr (hk.trans hh)
  have hq := Real.rpow_le_rpow (by positivity) hs (inv_nonneg.mpr hθ.le)
  rw [Real.rpow_rpow_inv (by positivity) hθ.ne',inv_div] at hq
  exact hq

end Kirchhoff.Sharp

#print axioms Kirchhoff.Sharp.slope_radius_balance
