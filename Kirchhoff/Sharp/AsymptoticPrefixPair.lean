module

public import Kirchhoff.Sharp.AsymptoticPrefixMotion

@[expose] public section

/-!
# A two-frequency primitive at the half-frequency moment

The coefficients are regular when the frequencies coincide. The mean
part and the two oscillatory products are kept in one expression. Its
error always has a gain of one half power of frequency.
-/

noncomputable section
namespace Kirchhoff.Sharp.Prefix

open Real Set Filter Finset Necessary

variable {T t U : ℝ} {X : Flow} {i j : ℕ}

def p (i j : ℕ) := freq i * freq i / (2 * (w i + w j) * (freq i + freq j))
def q (i j : ℕ) := freq i * freq j / (2 * (w i + w j) * (freq i + freq j))

theorem p_nonneg (i j : ℕ) : 0 ≤ p i j := by
  have hi := freq_pos i
  have hj := freq_pos j
  have ha := w_pos i
  have hb := w_pos j
  unfold p
  positivity

theorem q_nonneg (i j : ℕ) : 0 ≤ q i j := by
  have hi := freq_pos i
  have hj := freq_pos j
  have ha := w_pos i
  have hb := w_pos j
  unfold q
  positivity

theorem pq_bound (i j : ℕ) : p i j + q i j ≤ w i := by
  have hi := freq_pos i
  have hj := freq_pos j
  have ha := w_pos i
  have hb := w_pos j
  rw [p,q, ← add_div, ← mul_add,div_le_iff₀ (by positivity), ← mul_assoc (w i)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← w_mul i]
  exact mul_le_mul_of_nonneg_left (by linarith only [ha,hb]) ha.le

theorem p_le (i j : ℕ) : p i j ≤ w i :=
  (le_add_of_nonneg_right (q_nonneg i j)).trans (pq_bound i j)

theorem q_le (i j : ℕ) : q i j ≤ w i :=
  (le_add_of_nonneg_left (p_nonneg i j)).trans (pq_bound i j)

theorem cancel₁ (i j : ℕ) : 2 * (q i j * freq j - p i j * freq i) =
    (w j - w i) * freq i := by
  have hf := add_pos (freq_pos i) (freq_pos j)
  have hw := add_pos (w_pos i) (w_pos j)
  have hk : freq j - freq i = (w j - w i) * (w i + w j) := by
    linarith only [w_sq i,w_sq j]
  unfold p q
  field_simp
  linarith only [congrArg (fun x : ℝ => freq i * x * (freq i + freq j)) hk]

theorem cancel₂ (i j : ℕ) : q i j * freq i = p i j * freq j := by
  unfold p q
  ring

def bracket (X : Flow) (i j : ℕ) (t : ℝ) :=
  w i * (s X i t * y X j j t) + p i j * (a X j i t * a X j j t) +
    q i j * (invC X j t * (b X i t * b X j t))

def rem (X : Flow) (i j : ℕ) (t : ℝ) :=
  w i * (s X i t * errA X j j t) +
  p i j * (errA X j i t * a X j j t + a X j i t * errA X j j t) +
  q i j * (dInvC X j t * (b X i t * b X j t) +
    invC X j t * (errB X j i t * b X j t + b X i t * errB X j j t))

def leading (X : Flow) (i j : ℕ) (t : ℝ) :=
  z X i t * (w i * y X j j t + (w j - w i) * a X j j t)

def pair (X : Flow) (i j : ℕ) (t : ℝ) := invR X j t * bracket X i j t

def residual (X : Flow) (i j : ℕ) (t : ℝ) :=
  dInvR X j t * bracket X i j t + invR X j t * rem X i j t

theorem bracket_deriv (h : X.Valid T) (ht : t ∈ Ico 0 T) (i j : ℕ) :
    HasDerivWithinAt (bracket X i j) (leading X i j t + rem X i j t) (Ici 0) t := by
  have h₁ := ((s_deriv h ht i).fun_mul (y_deriv h ht j j)).const_mul (w i)
  have h₂ := ((a_deriv h ht j i).fun_mul (a_deriv h ht j j)).const_mul (p i j)
  have h₃ := ((invC_deriv h ht j).fun_mul
    ((b_deriv h ht j i).fun_mul (b_deriv h ht j j))).const_mul (q i j)
  apply ((h₁.fun_add h₂).fun_add h₃).congr_deriv
  have hc : invC X j t * c X j t = 1 := inv_mul_cancel₀ (c_pos ..).ne'
  have hci := congrArg (fun x : ℝ => x * (q i j * 2 * (freq i * a X j i t * b X j t +
    freq j * b X i t * a X j j t))) hc
  have h₄ := congrArg (fun x : ℝ => x * (b X i t * a X j j t)) (cancel₁ i j)
  have h₅ := congrArg (fun x : ℝ => x * (a X j i t * b X j t)) (cancel₂ i j)
  unfold leading rem z
  linarith only [hci,h₄,h₅]

theorem pair_deriv (h : X.Valid T) (ht : t ∈ Ico 0 T) (i j : ℕ) :
    HasDerivWithinAt (pair X i j)
      (invR X j t * leading X i j t + residual X i j t) (Ici 0) t := by
  apply ((invR_deriv h ht j).fun_mul (bracket_deriv h ht i j)).congr_deriv
  unfold residual
  ring

#print axioms cancel₁
#print axioms pair_deriv

end Kirchhoff.Sharp.Prefix
