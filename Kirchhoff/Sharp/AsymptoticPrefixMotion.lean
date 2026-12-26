module

public import Kirchhoff.Sharp.AsymptoticPrefix

@[expose] public section

/-!
# The phase variables below a given frequency

Both oscillators use the coefficient at the larger index. The error
in the rotation law contains either the derivative of the retained
strain or the omitted strain times a frequency.
-/

noncomputable section
namespace Kirchhoff.Sharp.Prefix

open Real Set Filter Finset Necessary

variable {T t U : ℝ} {X : Flow} {i j : ℕ}

def invC (X : Flow) (j : ℕ) (t : ℝ) := (c X j t)⁻¹
def invR (X : Flow) (j : ℕ) (t : ℝ) := (2 * root X j t)⁻¹
def dInvC (X : Flow) (j : ℕ) (t : ℝ) := -(dc X j t) / c X j t ^ 2
def dInvR (X : Flow) (j : ℕ) (t : ℝ) := -(dc X j t) / (4 * c X j t * root X j t)
def errA (X : Flow) (j i : ℕ) (t : ℝ) :=
  -(gap X j t * z X i t + dc X j t * g X j i t) / c X j t
def errB (X : Flow) (j i : ℕ) (t : ℝ) :=
  -(2 * (freq i * gap X j t) * s X i t)

theorem invC_le (X : Flow) (j : ℕ) (t : ℝ) : |invC X j t| ≤ 1 := by
  rw [invC,abs_inv,abs_of_pos (c_pos ..)]
  exact inv_le_one_of_one_le₀ (c_ge ..)

theorem invR_le (X : Flow) (j : ℕ) (t : ℝ) : |invR X j t| ≤ 1 := by
  have h : 1 ≤ 2 * root X j t := by linarith only [root_ge X j t]
  rw [invR,abs_inv,abs_of_pos (zero_lt_one.trans_le h)]
  exact inv_le_one_of_one_le₀ h

theorem s_deriv (h : X.Valid T) (ht : t ∈ Ico 0 T) (i : ℕ) :
    HasDerivWithinAt (s X i) (z X i t) (Ici 0) t := Truncation.x_deriv h ht i

theorem c_deriv (h : X.Valid T) (ht : t ∈ Ico 0 T) (j : ℕ) :
    HasDerivWithinAt (c X j) (dc X j t) (Ici 0) t := (Truncation.S_deriv h ht j).const_add 1

theorem root_deriv (h : X.Valid T) (ht : t ∈ Ico 0 T) (j : ℕ) :
    HasDerivWithinAt (root X j) (dc X j t / (2 * root X j t)) (Ici 0) t :=
  (c_deriv h ht j).sqrt (c_pos ..).ne'

theorem invC_deriv (h : X.Valid T) (ht : t ∈ Ico 0 T) (j : ℕ) :
    HasDerivWithinAt (invC X j) (dInvC X j t) (Ici 0) t :=
  (c_deriv h ht j).inv (c_pos ..).ne'

theorem invR_deriv (h : X.Valid T) (ht : t ∈ Ico 0 T) (j : ℕ) :
    HasDerivWithinAt (invR X j) (dInvR X j t) (Ici 0) t := by
  have hr := root_pos X j t
  have hc := c_pos X j t
  apply (((root_deriv h ht j).const_mul 2).inv
    (mul_pos (by norm_num : (0:ℝ) < 2) hr).ne').congr_deriv
  rw [dInvR,mul_pow,root_sq]
  field_simp
  ring

theorem g_deriv (h : X.Valid T) (ht : t ∈ Ico 0 T) (j i : ℕ) :
    HasDerivWithinAt (g X j i) (-z X i t + errA X j i t) (Ici 0) t := by
  have hp : HasDerivWithinAt (fun r => X.p i r ^ 2) (-X.c t * z X i t) (Ici 0) t :=
    Truncation.v_deriv h ht i
  have hc := c_pos X j t
  apply (hp.div (c_deriv h ht j) hc.ne').congr_deriv
  rw [errA,gap,g]
  field_simp
  ring

theorem a_deriv (h : X.Valid T) (ht : t ∈ Ico 0 T) (j i : ℕ) :
    HasDerivWithinAt (a X j i) (-2 * z X i t + errA X j i t) (Ici 0) t := by
  apply ((g_deriv h ht j i).fun_sub (s_deriv h ht i)).congr_deriv
  ring

theorem y_deriv (h : X.Valid T) (ht : t ∈ Ico 0 T) (j i : ℕ) :
    HasDerivWithinAt (y X j i) (errA X j i t) (Ici 0) t := by
  apply ((g_deriv h ht j i).fun_add (s_deriv h ht i)).congr_deriv
  ring

theorem b_deriv (h : X.Valid T) (ht : t ∈ Ico 0 T) (j i : ℕ) :
    HasDerivWithinAt (b X i) (2*freq i*c X j t*a X j i t + errB X j i t) (Ici 0) t := by
  have hc := c_pos X j t
  apply ((((h.dq i t ht).const_mul (freq i)).const_mul 2).fun_mul
    (h.dp i t ht)).congr_deriv
  rw [a,g,errB,gap,s,Truncation.x]
  field_simp
  ring

namespace Control

theorem dInvC_le (h : Control X t U) (j : ℕ) :
    |dInvC X j t| ≤ w j * U := by
  rw [dInvC,abs_div,abs_neg,abs_of_nonneg (sq_nonneg (c X j t))]
  exact (div_le_self (abs_nonneg _) (one_le_pow₀ (c_ge ..))).trans (h.abs_dc j)

theorem dInvR_le (h : Control X t U) (j : ℕ) :
    |dInvR X j t| ≤ w j * U := by
  have hd : 1 ≤ 4 * c X j t * root X j t :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (by norm_num) (c_ge ..)) (root_ge ..)
  rw [dInvR,abs_div,abs_neg,abs_of_pos (zero_lt_one.trans_le hd)]
  exact (div_le_self (abs_nonneg _) hd).trans (h.abs_dc j)

theorem errA_le (h : Control X t U) (hij : i ≤ j) :
    |errA X j i t| ≤ 2 * (w j * U * X.e i t) := by
  rw [errA,abs_div,abs_neg,abs_of_pos (c_pos ..),two_mul]
  apply (div_le_self (abs_nonneg _) (c_ge ..)).trans
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (h.gap_nonneg j),abs_of_nonneg (g_nonneg ..)]
  refine add_le_add ?_ (mul_le_mul (h.abs_dc j)
    ((g_le ..).trans ((le_add_of_nonneg_right (s_nonneg X i t)).trans_eq (e_eq ..).symm))
    (g_nonneg ..) (mul_nonneg (w_pos j).le h.nonneg))
  refine (mul_le_mul_of_nonneg_left (abs_z ..) (h.gap_nonneg j)).trans ?_
  rw [← mul_assoc,mul_comm (gap X j t)]
  exact mul_le_mul_of_nonneg_right (h.freq_gap hij) (X.e_nonneg ..)

theorem errB_le (h : Control X t U) (hij : i ≤ j) :
    |errB X j i t| ≤ 2 * (w j * U * X.e i t) := by
  have h₁ := mul_nonneg (freq_pos i).le (h.gap_nonneg j)
  rw [errB,abs_neg,abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    h₁) (s_nonneg ..)),mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (h.freq_gap hij) (s_le ..) (s_nonneg ..)
      (mul_nonneg (w_pos _).le h.nonneg)) (by norm_num)

end Control

#print axioms b_deriv
#print axioms Control.errA_le
#print axioms Control.errB_le

end Kirchhoff.Sharp.Prefix
