module

public import Kirchhoff.Sharp.Basic

@[expose] public section

/-!
# Iterated logarithms on the whole positive frequency axis

The floor is inactive above an explicit finite threshold at every
fixed depth. The index zero denotes a single logarithm to power q
in the spectral denominator.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real

def logFloor (x : ℝ) : ℝ := log (max (exp 1) x)

def tower : ℕ → ℝ
  | 0 => 1
  | n+1 => exp (tower n)

def iterFactor (q : ℝ) : ℕ → ℝ → ℝ
  | 0, x => x ^ (q - 1)
  | n+1, x => logFloor x * iterFactor q n (logFloor x)

def iterWait (L q : ℝ) (n j : ℕ) : ℝ :=
  1 / ((L+j) * iterFactor q n (L+j))

def iterWeight (q : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  x / (logFloor x * iterFactor q n (logFloor x))

theorem one_le_logFloor (x : ℝ) : 1 ≤ logFloor x := by
  simpa only [logFloor, Real.log_exp] using Real.log_le_log (exp_pos 1) (le_max_left _ x)

theorem logFloor_pos (x : ℝ) : 0 < logFloor x :=
  zero_lt_one.trans_le (one_le_logFloor x)

theorem logFloor_mono : Monotone logFloor := by
  intro x y h
  exact Real.log_le_log ((exp_pos _).trans_le (le_max_left _ _)) (max_le_max le_rfl h)

theorem logFloor_eq {x : ℝ} (h : exp 1 ≤ x) : logFloor x = log x := by
  rw [logFloor, max_eq_right h]

theorem one_le_tower (n : ℕ) : 1 ≤ tower n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [tower]
    exact (Real.one_lt_exp_iff.mpr (zero_lt_one.trans_le ih)).le

theorem iterFactor_pos {x : ℝ} (hx : 0 < x) (q : ℝ) (n : ℕ) :
    0 < iterFactor q n x := by
  induction n generalizing x with
  | zero => exact Real.rpow_pos_of_pos hx _
  | succ n ih =>
    rw [iterFactor]
    exact mul_pos (logFloor_pos _) (ih (logFloor_pos _))

theorem iterWait_pos {L : ℝ} (hL : 0 < L) (q : ℝ) (n j : ℕ) :
    0 < iterWait L q n j :=
  one_div_pos.mpr (mul_pos (by positivity) (iterFactor_pos (by positivity) q n))

end Kirchhoff.Sharp

