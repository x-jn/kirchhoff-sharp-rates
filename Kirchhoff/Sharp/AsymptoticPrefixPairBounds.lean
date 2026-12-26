module

public import Kirchhoff.Sharp.AsymptoticPrefixPair

@[expose] public section

/-!
# Uniform bounds for the two-frequency error

Each correction is charged to the smaller weight. Every error in
its derivative costs at most one further half power of the larger
frequency and the half-frequency moment of the solution.
-/

noncomputable section
namespace Kirchhoff.Sharp.Prefix

open Real Set Filter Finset Necessary

variable {T t U : ℝ} {X : Flow} {i j : ℕ}

def mismatch (X : Flow) (i j : ℕ) (t : ℝ) :=
  w i * (z X i t * s X j t) * ((root X j t)⁻¹ - (root X i t)⁻¹)

theorem pair_identity (X : Flow) (i j : ℕ) (t : ℝ) :
    invR X j t * leading X i j t -
      w j * invR X j t * a X j j t * z X i t -
      (w i * z X i t / root X i t) * s X j t = mismatch X i j t := by
  unfold leading mismatch a y invR
  ring

private theorem prod {x y A B : ℝ} (h : |x| ≤ A) (k : |y| ≤ B) :
    |x*y| ≤ A*B := by
  rw [abs_mul]
  exact mul_le_mul h k (abs_nonneg _) ((abs_nonneg _).trans h)

private theorem add {x y A B : ℝ} (h : |x| ≤ A) (k : |y| ≤ B) :
    |x+y| ≤ A+B := (abs_add_le ..).trans (add_le_add h k)

private theorem pw (i j : ℕ) : |p i j| ≤ w i :=
  (abs_of_nonneg (p_nonneg i j)).le.trans (p_le i j)

private theorem qw (i j : ℕ) : |q i j| ≤ w i :=
  (abs_of_nonneg (q_nonneg i j)).le.trans (q_le i j)

theorem bracket_le (X : Flow) (i j : ℕ) (t : ℝ) :
    |bracket X i j t| ≤ 3 * (w i * X.e i t * X.e j t) := by
  have h₁ := prod (abs_of_pos (w_pos i)).le (prod
    ((abs_of_nonneg (s_nonneg X i t)).le.trans (s_le ..)) (abs_y X j j t))
  have h₂ := prod (pw i j) (prod (abs_a X j i t) (abs_a X j j t))
  have h₃ := prod (qw i j) (prod (invC_le X j t) (prod (abs_b X i t) (abs_b X j t)))
  exact (add (add h₁ h₂) h₃).trans_eq (by ring)

theorem pair_le (X : Flow) (i j : ℕ) (t : ℝ) :
    |pair X i j t| ≤ 3 * (w i * X.e i t * X.e j t) := by
  exact (prod (invR_le X j t) (bracket_le X i j t)).trans_eq (one_mul _)

namespace Control

theorem rem_le (h : Control X t U) (hij : i ≤ j) :
    |rem X i j t| ≤ 11 * U * (w i * X.e i t) * (w j * X.e j t) := by
  have h₁ := prod (abs_of_pos (w_pos i)).le (prod
    ((abs_of_nonneg (s_nonneg X i t)).le.trans (s_le ..)) (h.errA_le (le_refl j)))
  have h₂ := prod (pw i j) (add (prod (h.errA_le hij) (abs_a X j j t))
    (prod (abs_a X j i t) (h.errA_le (le_refl j))))
  have h₃ := prod (qw i j) (add (prod (h.dInvC_le j) (prod (abs_b X i t) (abs_b X j t)))
    (prod (invC_le X j t) (add (prod (h.errB_le hij) (abs_b X j t))
      (prod (abs_b X i t) (h.errB_le (le_refl j))))))
  exact (add (add h₁ h₂) h₃).trans_eq (by ring)

theorem residual_le (h : Control X t U) (hij : i ≤ j) :
    |residual X i j t| ≤ 14 * U * (w i * X.e i t) * (w j * X.e j t) := by
  exact (add (prod (h.dInvR_le j) (bracket_le X i j t))
    (prod (invR_le X j t) (h.rem_le hij))).trans_eq (by ring)

theorem inv_diff (h : Control X t U) (hij : i ≤ j) :
    |(root X j t)⁻¹ - (root X i t)⁻¹| ≤ gap X i t := by
  have hi := root_pos X i t
  have hj := root_pos X j t
  have hr : root X i t ≤ root X j t := Real.sqrt_le_sqrt (c_mono X t hij)
  have hh : (root X i t)⁻¹ - (root X j t)⁻¹ =
      (root X j t - root X i t) / (root X i t * root X j t) := by field_simp
  rw [abs_sub_comm,hh,abs_of_nonneg (div_nonneg (sub_nonneg.mpr hr) (mul_pos hi hj).le)]
  apply (div_le_self (sub_nonneg.mpr hr)
    (one_le_mul_of_one_le_of_one_le (root_ge ..) (root_ge ..))).trans
  have hl := le_mul_of_one_le_right (sub_nonneg.mpr hr)
    (show 1 ≤ root X j t + root X i t by linarith only [root_ge X j t,hi])
  unfold gap
  linarith only [hl,root_sq X i t,root_sq X j t,h.c_le j]

theorem mismatch_le (h : Control X t U) (hij : i ≤ j) :
    |mismatch X i j t| ≤ U * (w i * X.e i t) * (w j * X.e j t) := by
  have h₁ := prod (abs_of_pos (w_pos i)).le (prod (abs_z X i t)
    ((abs_of_nonneg (s_nonneg X j t)).le.trans (s_le ..)))
  apply (prod h₁ (h.inv_diff hij)).trans
  have h₂ : freq i * gap X i t ≤ w j * U :=
    (h.freq_gap (le_refl i)).trans (mul_le_mul_of_nonneg_right (w_mono hij) h.nonneg)
  have h₃ := mul_le_mul_of_nonneg_right h₂
    (mul_nonneg (mul_nonneg (w_pos i).le (X.e_nonneg i t)) (X.e_nonneg j t))
  linarith only [h₃]

theorem joint_le (h : Control X t U) (hij : i ≤ j) :
    |mismatch X i j t + residual X i j t| ≤
      15 * U * (w i * X.e i t) * (w j * X.e j t) :=
  (add (h.mismatch_le hij) (h.residual_le hij)).trans_eq (by ring)

end Control

#print axioms pair_identity
#print axioms pair_le
#print axioms Control.joint_le

end Kirchhoff.Sharp.Prefix
