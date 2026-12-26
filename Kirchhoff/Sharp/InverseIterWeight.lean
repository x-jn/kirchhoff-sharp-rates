module

public import Kirchhoff.Sharp.ScheduleIterDefs
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Eventual monotonicity of the iterated-logarithmic weights

The increment of a logarithmic factor is estimated before passing to
the next level. This argument also covers the flat region of each floor.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set

variable {x y q : ℝ} {n : ℕ}

theorem iterWeight_pos (hx : 0 < x) (q : ℝ) (n : ℕ) : 0 < iterWeight q n x :=
  div_pos hx (mul_pos (logFloor_pos _) (iterFactor_pos (logFloor_pos _) q n))

private theorem logFloor_increment (hx : 0 < x) (hxy : x ≤ y) :
    logFloor y - logFloor x ≤ log y - log x := by
  have hy := hx.trans_le hxy
  have hx' := (exp_pos 1).trans_le (le_max_left _ x)
  have hy' := (exp_pos 1).trans_le (le_max_left _ y)
  rw [logFloor, logFloor, ← log_div hy'.ne' hx'.ne', ← log_div hy.ne' hx.ne']
  apply log_le_log (by positivity)
  rw [div_le_div_iff₀ hx' hx, max_mul_of_nonneg _ _ hx.le]
  refine max_le ?_ ?_
  · exact (mul_le_mul_of_nonneg_left hxy (exp_pos _).le).trans
      ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hy.le))
  · exact mul_le_mul_of_nonneg_left (le_max_right _ _) hy.le

private theorem floor_compress (hx : 0 < x) (hxy : x ≤ y) :
    logFloor x * (log (logFloor y) - log (logFloor x)) ≤ log y - log x := by
  have h₁ := logFloor_pos x
  have h₂ := logFloor_pos y
  have h := log_le_sub_one_of_pos (div_pos h₂ h₁)
  rw [log_div h₂.ne' h₁.ne'] at h
  exact (mul_le_mul_of_nonneg_left h h₁.le).trans
    ((show logFloor x * (logFloor y / logFloor x - 1) = logFloor y - logFloor x by
      field_simp).trans_le (logFloor_increment hx hxy))

theorem iterFactor_log_increment (hx : 0 < x) (hxy : x ≤ y) (q : ℝ) (n : ℕ) :
    log (iterFactor q n y) - log (iterFactor q n x) ≤ (|q-1| + (n:ℝ)) * (log y - log x) := by
  induction n generalizing x y with
  | zero =>
    rw [iterFactor, iterFactor, log_rpow (hx.trans_le hxy), log_rpow hx, Nat.cast_zero,
      add_zero, ← mul_sub]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (sub_nonneg.mpr (log_le_log hx hxy))
  | succ n ih =>
    have h₁ := logFloor_pos x
    have h₂ := logFloor_pos y
    have h₃ := logFloor_mono hxy
    have h₄ := ih h₁ h₃
    have h₅ := (le_mul_of_one_le_left (sub_nonneg.mpr (log_le_log h₁ h₃))
      (one_le_logFloor x)).trans (floor_compress hx hxy)
    rw [iterFactor, iterFactor, log_mul h₂.ne' (iterFactor_pos h₂ q n).ne',
      log_mul h₁.ne' (iterFactor_pos h₁ q n).ne', Nat.cast_succ]
    linarith only [h₄, h₅, mul_le_mul_of_nonneg_left h₅ (by positivity : 0 ≤ |q-1| + (n:ℝ))]

theorem iterWeight_mono (q : ℝ) (n : ℕ) :
    ∃ x₀ > 0, MonotoneOn (iterWeight q n) (Ici x₀) := by
  let B := |q-1| + (n:ℝ)
  refine ⟨exp (1+B), exp_pos _, ?_⟩
  intro x hx y _ hxy
  have hx' := (exp_pos _).trans_le (mem_Ici.mp hx)
  have hy' := hx'.trans_le hxy
  have h₁ := logFloor_pos x
  have h₂ := logFloor_pos y
  have h₃ := logFloor_mono hxy
  have hB : 1 + B ≤ logFloor x := by
    apply (le_log_iff_exp_le ((exp_pos 1).trans_le (le_max_left _ x))).mpr
    exact (mem_Ici.mp hx).trans (le_max_right _ _)
  have hinc := iterFactor_log_increment h₁ h₃ q n
  have hs := (mul_le_mul_of_nonneg_right hB (sub_nonneg.mpr
    (log_le_log h₁ h₃))).trans (floor_compress hx' hxy)
  rw [← log_le_log_iff (iterWeight_pos hx' q n) (iterWeight_pos hy' q n)]
  unfold iterWeight
  rw [log_div hx'.ne' (mul_pos h₁ (iterFactor_pos h₁ q n)).ne',
    log_div hy'.ne' (mul_pos h₂ (iterFactor_pos h₂ q n)).ne',
    log_mul h₁.ne' (iterFactor_pos h₁ q n).ne', log_mul h₂.ne' (iterFactor_pos h₂ q n).ne']
  unfold B at hs
  linarith only [hs, hinc]

#print axioms iterWeight_mono

end Kirchhoff.Sharp
