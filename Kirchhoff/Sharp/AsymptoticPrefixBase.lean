module

public import Kirchhoff.Sharp.AsymptoticPrefixMotion

@[expose] public section

/-!
# The weighted actions with a diagonal correction

The half self-interaction in each numerator moves the omitted strain
in the main error from i to i+1. The remainder from its derivative
is cubic in the modal energies after summation.
-/

noncomputable section
namespace Kirchhoff.Sharp.Prefix

open Real Set Filter Finset Necessary

variable {T t U : ℝ} {X : Flow}

def base (X : Flow) (i : ℕ) (t : ℝ) :=
  w i * ((X.p i t ^ 2 + c X i t * s X i t + s X i t ^ 2 / 2) / root X i t)

def diagonal (X : Flow) (i : ℕ) (t : ℝ) :=
  -w i * (dc X i t * s X i t ^ 2 / (4 * c X i t * root X i t))

def flux (X : Flow) (i : ℕ) (t : ℝ) := w i * z X i t / root X i t

def baseSlope (X : Flow) (i : ℕ) (t : ℝ) :=
  diagonal X i t - w i * invR X i t * a X i i t * dc X i t -
    flux X i t * gap X (i+1) t

theorem base_deriv (h : X.Valid T) (ht : t ∈ Ico 0 T) (i : ℕ) :
    HasDerivWithinAt (base X i) (baseSlope X i t) (Ici 0) t := by
  have hp : HasDerivWithinAt (fun r => X.p i r ^ 2) (-X.c t * z X i t) (Ici 0) t :=
    Truncation.v_deriv h ht i
  have hs := s_deriv h ht i
  have hr := root_pos X i t
  have hc := c_pos X i t
  have hd := (hp.fun_add ((c_deriv h ht i).fun_mul hs)).fun_add ((hs.fun_pow 2).div_const 2)
  apply ((hd.div (root_deriv h ht i) hr.ne').const_mul (w i)).congr_deriv
  rw [baseSlope,diagonal,invR,a,g,flux,gap,c_succ]
  push_cast
  field_simp
  simp only [root_sq]
  ring

theorem base_nonneg (X : Flow) (i : ℕ) (t : ℝ) : 0 ≤ base X i t := by
  have hw := w_pos i
  have hc := c_pos X i t
  have hr := root_pos X i t
  have hs := s_nonneg X i t
  unfold base
  positivity

theorem base_bounds (h : X.Valid T) (ht : t ∈ Ico 0 T) (hk : Control X t U) (i : ℕ) :
    w i * X.e i t ≤ √X.C * base X i t ∧ base X i t ≤ X.C * (w i * X.e i t) := by
  have hr := root_pos X i t
  have hs := s_nonneg X i t
  have hc := c_pos X i t
  have he := (hk.c_le i).trans (h.upper _ ht)
  have hw := w_pos i
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt he)
      (base_nonneg X i t))
    change _ ≤ root X i t * base X i t
    rw [base,mul_left_comm,mul_div_cancel₀ _ hr.ne',e_eq]
    apply mul_le_mul_of_nonneg_left _ hw.le
    linarith only [le_mul_of_one_le_left hs (c_ge X i t),sq_nonneg (s X i t)]
  · have he' := (hk.c_le (i+1)).trans (h.upper _ ht)
    rw [c_succ] at he'
    rw [base,mul_left_comm X.C]
    apply mul_le_mul_of_nonneg_left _ hw.le
    apply (div_le_self (by positivity) (root_ge ..)).trans
    rw [e_eq]
    linarith only [mul_le_mul_of_nonneg_right he' hs,
      le_mul_of_one_le_left (sq_nonneg (X.p i t)) h.C_ge,sq_nonneg (s X i t)]

theorem flux_le (X : Flow) (i : ℕ) (t : ℝ) :
    |flux X i t| ≤ freq i ^ 2 * X.e i t := by
  have hw := w_pos i
  rw [flux,abs_div,abs_mul,abs_of_pos (w_pos i),abs_of_pos (root_pos ..)]
  apply (div_le_self (by positivity) (root_ge ..)).trans
  have hh : w i ≤ freq i := (le_mul_of_one_le_right (w_pos _).le (w_ge i)).trans_eq (w_mul i)
  rw [sq,mul_assoc]
  exact mul_le_mul hh (abs_z X i t) (abs_nonneg _) (freq_pos i).le

theorem Control.diagonal_le (h : Control X t U) (i : ℕ) :
    |diagonal X i t| ≤ U * (w i * X.e i t) ^ 2 := by
  have hu := h.nonneg
  have hw := w_pos i
  have hden : 1 ≤ 4 * c X i t * root X i t :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (c_ge ..)) (root_ge ..)
  rw [diagonal,abs_mul,abs_neg,abs_of_pos hw,abs_div,abs_of_pos (zero_lt_one.trans_le hden),
    abs_mul,abs_of_nonneg (sq_nonneg (s X i t))]
  apply (mul_le_mul_of_nonneg_left
    (div_le_self (mul_nonneg (abs_nonneg _) (sq_nonneg _)) hden) hw.le).trans
  have hk := mul_le_mul (h.abs_dc i)
    (pow_le_pow_left₀ (s_nonneg X i t) (s_le X i t) 2) (sq_nonneg _) (by positivity)
  exact (mul_le_mul_of_nonneg_left hk hw.le).trans_eq (by ring)

#print axioms base_deriv
#print axioms base_bounds

end Kirchhoff.Sharp.Prefix
