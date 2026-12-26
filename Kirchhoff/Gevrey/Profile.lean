module

public import Kirchhoff.Gevrey.Shift
public import Mathlib.Analysis.PSeries

@[expose] public section

noncomputable section
namespace Kirchhoff.Gevrey.FarSum

open Real

variable {a : ℝ} {L : Shift}

def total (L : Shift) := 1 + |∑' j, profile L j|

theorem total_pos (L : Shift) : 0 < total L := by unfold total; positivity

theorem profile_summable (_hL : L.Square a) : Summable (profile L) := L.sums

theorem profile_sum (hL : L.Square a) (s : Finset ℕ) :
    ∑ j ∈ s, profile L j ≤ total L := by
  apply ((profile_summable hL).sum_le_tsum s (fun j _ => (profile_pos hL j).le)).trans
  exact (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)

def profileFactor (a : ℝ) (L : Shift) : ℝ := 1 + (a * L.d - 1)⁻¹

theorem profileFactor_ge (_ha : 1 < a) (hL : L.Square a) : 1 ≤ profileFactor a L :=
  le_add_of_nonneg_right (inv_pos.mpr (sub_pos.mpr hL.growth)).le

theorem step_growth (ha : 1 < a) (hL : L.Square a) (j : ℕ) :
    a^j * profile L j * (a * L.d) ≤ a^(j+1) * profile L (j+1) := by
  have ha₀ := zero_lt_one.trans ha
  calc
    _ = a^(j+1) * (profile L j * L.d) := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (profile_step hL j) (by positivity)

theorem power_lower (ha : 1 < a) (hL : L.Square a) (j : ℕ) :
    (a * L.d)^j ≤ a^j * profile L j := by
  induction j with
  | zero => simp [profile_zero hL]
  | succ j ih =>
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right ih (zero_le_one.trans hL.growth.le)).trans
      (step_growth ha hL j)

theorem profile_past (ha : 1 < a) (hL : L.Square a) {j l : ℕ} (hjl : j ≤ l) :
    a^j * profile L j ≤ a^l * profile L l := by
  refine monotone_nat_of_le_succ (f := fun i => a^i * profile L i) ?_ hjl
  intro i
  have hi : 1 ≤ a^i * profile L i := (one_le_pow₀ hL.growth.le).trans (power_lower ha hL i)
  exact (le_mul_of_one_le_right (zero_le_one.trans hi) hL.growth.le).trans
    (step_growth ha hL i)

theorem profile_lower (ha : 1 < a) (hL : L.Square a) (j : ℕ) :
    1 + (j:ℝ) ≤ profileFactor a L * (a^j * profile L j) := by
  have hg := hL.growth
  have hc := sub_pos.mpr hg
  have hb := one_add_mul_sub_le_pow (show -1 ≤ a * L.d by linarith) j
  have hh := hb.trans (power_lower ha hL j)
  rw [profileFactor, add_mul, one_mul]
  apply add_le_add ((one_le_pow₀ hg.le).trans (power_lower ha hL j))
  rw [← div_eq_inv_mul, le_div_iff₀ hc]
  linarith only [hh]

end Kirchhoff.Gevrey.FarSum
