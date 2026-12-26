module

public import Kirchhoff.Sharp.InverseBoundary
public import Kirchhoff.Sharp.ScheduleDoubleWeight

@[expose] public section

/-!
# Monotonicity and analytic boundary for the double-log weight

Logarithmic increments give a tail of monotonicity for every real
exponent. A fixed geometric grid has a summable clock exactly above one.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Filter Set

variable {x y a q : ℝ}

private theorem shifted_increment {c : ℝ} (hc : 0 < c) (hx : 0 < x) (hxy : x ≤ y) :
    log (c+y) - log (c+x) ≤ log y - log x := by
  have hy := hx.trans_le hxy
  rw [← log_div (by positivity) (by positivity), ← log_div hy.ne' hx.ne']
  apply log_le_log (by positivity)
  rw [div_le_div_iff₀ (by positivity) hx]
  linarith only [mul_le_mul_of_nonneg_left hxy hc.le]

private theorem compress_increment {B : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hB : B ≤ x) :
    B * (log y - log x) ≤ y - x := by
  have h := log_le_sub_one_of_pos (div_pos (hx.trans_le hxy) hx)
  rw [log_div (hx.trans_le hxy).ne' hx.ne'] at h
  exact (mul_le_mul_of_nonneg_right hB (sub_nonneg.mpr (log_le_log hx hxy))).trans
    ((mul_le_mul_of_nonneg_left h hx.le).trans_eq (by field_simp))

theorem doubleWeight_pos (hx : 0 < x) (q : ℝ) : 0 < doubleWeight q x := by
  have h₁ := log_pos ((one_lt_exp_iff.mpr zero_lt_one).trans (lt_add_of_pos_right _ hx))
  have h₂ : 1 < log (exp (exp 1) + x) :=
    (one_lt_exp_iff.mpr zero_lt_one).trans
      ((lt_log_iff_exp_lt (by positivity)).mpr (lt_add_of_pos_right _ hx))
  have h₃ := log_pos h₂
  unfold doubleWeight
  positivity

theorem doubleWeight_mono (q : ℝ) :
    ∃ x₀ > 0, MonotoneOn (doubleWeight q) (Ici x₀) := by
  let Q := max q 0
  have hQ : 0 ≤ Q := le_max_right _ _
  refine ⟨exp (1+Q), exp_pos _, ?_⟩
  intro x hx y _ hxy
  have hx' := (exp_pos _).trans_le (mem_Ici.mp hx)
  have hy' := hx'.trans_le hxy
  have h₁ : 1 + Q ≤ log (exp 1 + x) := (le_log_iff_exp_le (by positivity)).mpr
    ((mem_Ici.mp hx).trans (le_add_of_nonneg_left (exp_pos _).le))
  have h₂ : 1 + Q ≤ log (exp (exp 1) + x) := (le_log_iff_exp_le (by positivity)).mpr
    ((mem_Ici.mp hx).trans (le_add_of_nonneg_left (exp_pos _).le))
  have h₂' := lt_of_lt_of_le (show 0 < 1+Q by positivity) h₂
  have h₃ : 1 ≤ log (log (exp (exp 1) + x)) := by
    apply (le_log_iff_exp_le h₂').mpr
    exact (le_log_iff_exp_le (by positivity)).mpr (le_add_of_nonneg_right hx'.le)
  have h₁' := lt_of_lt_of_le (show 0 < 1+Q by positivity) h₁
  have h₃' := one_pos.trans_le h₃
  have hm (c : ℝ) (hc : 0 < c) : log (c+x) ≤ log (c+y) :=
    log_le_log (by positivity) (add_le_add_right hxy c)
  have ha := hm _ (exp_pos 1)
  have hb := hm _ (exp_pos (exp 1))
  have hc := log_le_log h₂' hb
  have hA := (compress_increment h₁' ha h₁).trans (shifted_increment (exp_pos _) hx' hxy)
  have hB := (compress_increment h₂' hb h₂).trans (shifted_increment (exp_pos _) hx' hxy)
  have hC := compress_increment h₃' hc h₃
  rw [one_mul] at hC
  have hD := (mul_le_mul_of_nonneg_left hC (by positivity : 0 ≤ 1+Q)).trans hB
  have hE := mul_le_mul_of_nonneg_left hD hQ
  have hF := mul_le_mul_of_nonneg_right (show q ≤ Q from le_max_left _ _) (sub_nonneg.mpr
    (log_le_log h₃' hc))
  have h₁'' := h₁'.trans_le ha
  have h₃'' := h₃'.trans_le hc
  rw [← log_le_log_iff (doubleWeight_pos hx' q) (doubleWeight_pos hy' q)]
  unfold doubleWeight
  rw [log_div hx'.ne' (by positivity), log_div hy'.ne' (by positivity),
    log_mul h₁'.ne' (by positivity), log_mul h₁''.ne' (by positivity),
    log_rpow h₃', log_rpow h₃'']
  apply le_of_mul_le_mul_left _ (show 0 < 1+Q by positivity)
  linarith only [hA, hE, mul_le_mul_of_nonneg_left hF (by positivity : 0 ≤ 1+Q)]

theorem double_grid_bounds (ha : 1 < a) (q : ℝ) :
    ∃ m > 0, ∃ M > 0, ∀ j : ℕ,
      m * doubleWait (exp 1) q j ≤ doubleWeight q (a^j) / a^j ∧
      doubleWeight q (a^j) / a^j ≤ M * doubleWait (exp 1) q j := by
  obtain ⟨m, hm, M, hM, he⟩ := Schedule.double_weight_compare ha le_rfl q one_pos one_pos
  refine ⟨m, hm, M, hM, fun j => ?_⟩
  have hx := pow_pos (one_pos.trans ha) j
  obtain ⟨hl, hu⟩ := he j (a^j) (one_mul _).le (one_mul _).ge
  rw [le_div_iff₀ hx, div_le_iff₀ hx, mul_right_comm, mul_right_comm M]
  exact ⟨by simpa only [mul_assoc] using hl, by simpa only [mul_assoc] using hu⟩

theorem double_grid_summable (ha : 1 < a) :
    Summable (fun j : ℕ => doubleWeight q (a^j) / a^j) ↔ 1 < q := by
  obtain ⟨m, hm, M, hM, he⟩ := double_grid_bounds ha q
  have hL := one_lt_exp_iff.mpr zero_lt_one
  rw [← doubleWait_summable_iff hL]
  constructor
  · intro hs
    exact Summable.of_nonneg_of_le (fun j => (doubleWait_pos hL q j).le)
      (fun j => (le_inv_mul_iff₀ hm).mpr (he j).1) (hs.mul_left m⁻¹)
  · intro hs
    exact Summable.of_nonneg_of_le (fun j => (div_pos
      (doubleWeight_pos (pow_pos (one_pos.trans ha) j) q) (pow_pos (one_pos.trans ha) j)).le)
      (fun j => (he j).2) (hs.mul_left M)

#print axioms doubleWeight_mono
#print axioms double_grid_summable

end Kirchhoff.Sharp
