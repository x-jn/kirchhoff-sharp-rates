module

public import Kirchhoff.Sharp.WeakTraceCut

@[expose] public section

/-!
# Uniform differential inequalities for the truncations

The derivative of the omitted energy equals the omitted strain times
the derivative of the retained strain. This identity only differentiates
finite sums. It avoids any assumption of a bound on the derivative of
the full stiffness.
-/

noncomputable section
namespace Kirchhoff.Sharp.Truncation

open Real Set Filter Finset Escape Necessary

variable {N n : ℕ} {X : Flow} {T t : ℝ}

def z (X : Flow) (t : ℝ) (n : ℕ) := freq n * (2 * x X t n * v X t n)

def slope (X : Flow) (N : ℕ) (t : ℝ) := ∑ n ∈ range N, z X t n

def tail (X : Flow) (N : ℕ) (t : ℝ) := X.c t - (1 + S N (x X t))

def modeSlope (X : Flow) (N n : ℕ) (t : ℝ) :=
  slope X N t * x X t n^2 - tail X N t * z X t n

def costSlope (X : Flow) (N : ℕ) (t : ℝ) :=
  (∑ n ∈ range N, freq n * modeSlope X N n t) + N * (tail X N t * slope X N t)

theorem x_deriv (h : X.Valid T) (ht : t ∈ Ico 0 T) (n : ℕ) :
    HasDerivWithinAt (fun r => x X r n ^ 2) (z X t n) (Ici 0) t := by
  apply (((h.dq n t ht).const_mul (freq n)).fun_pow 2).congr_deriv
  unfold z x v
  push_cast
  ring

theorem v_deriv (h : X.Valid T) (ht : t ∈ Ico 0 T) (n : ℕ) :
    HasDerivWithinAt (fun r => v X r n ^ 2) (-X.c t * z X t n) (Ici 0) t := by
  apply ((h.dp n t ht).fun_pow 2).congr_deriv
  unfold z x v
  push_cast
  ring

theorem S_deriv (h : X.Valid T) (ht : t ∈ Ico 0 T) (N : ℕ) :
    HasDerivWithinAt (fun r => S N (x X r)) (slope X N t) (Ici 0) t :=
  HasDerivWithinAt.fun_sum (u := range N) fun n _ => x_deriv h ht n

theorem H_deriv (h : X.Valid T) (ht : t ∈ Ico 0 T) (N : ℕ) :
    HasDerivWithinAt (fun r => H N X.E (x X r) (v X r))
      (tail X N t * slope X N t) (Ici 0) t := by
  have hs := S_deriv h ht N
  have hv := HasDerivWithinAt.fun_sum (u := range N) fun n _ => v_deriv h ht n
  rw [← Finset.mul_sum] at hv
  apply (((hv.fun_add (hs.const_mul 1)).fun_add ((hs.fun_pow 2).div_const 2)).const_sub X.E).congr_deriv
  unfold tail slope
  push_cast
  ring

theorem mode_deriv (h : X.Valid T) (ht : t ∈ Ico 0 T) (N n : ℕ) :
    HasDerivWithinAt (mode X N n) (modeSlope X N n t) (Ici 0) t := by
  apply ((v_deriv h ht n).fun_add
    (((S_deriv h ht N).const_add 1).fun_mul (x_deriv h ht n))).congr_deriv
  unfold modeSlope tail
  ring

theorem U_deriv (h : X.Valid T) (ht : t ∈ Ico 0 T) (N : ℕ) :
    HasDerivWithinAt (U X N) (costSlope X N t) (Ici 0) t :=
  (HasDerivWithinAt.fun_sum (u := range N) fun n _ => (mode_deriv h ht N n).const_mul (freq n)).fun_add
    ((H_deriv h ht N).const_mul (N:ℝ))

theorem z_le (X : Flow) (t : ℝ) (N n : ℕ) : |z X t n| ≤ freq n * mode X N n t := by
  unfold z
  rw [abs_mul, abs_of_pos (freq_pos n)]
  apply mul_le_mul_of_nonneg_left _ (freq_pos n).le
  refine le_trans ?_ (D_lower ..)
  rw [abs_le]
  constructor <;> linarith only [sq_nonneg (x X t n + v X t n), sq_nonneg (x X t n - v X t n)]

theorem slope_le (X : Flow) (t : ℝ) (N : ℕ) : |slope X N t| ≤ low N (x X t) (v X t) :=
  (abs_sum_le_sum_abs ..).trans (sum_le_sum fun n _ => z_le X t N n)

theorem tail_abs_le (h : X.Valid T) (hs : Compatible X T) (ht : t ∈ Ico 0 T) (N : ℕ) :
    |tail X N t| ≤ H N X.E (x X t) (v X t) := by
  have h0 : 0 ≤ tail X N t := by unfold tail; linarith only [S_le hs ht N]
  rw [abs_of_nonneg h0]
  exact strain_tail_le h hs ht N

theorem modeSlope_le (h : X.Valid T) (hs : Compatible X T) (ht : t ∈ Ico 0 T)
    (hn : n ∈ range N) : |modeSlope X N n t| ≤ U X N t * mode X N n t := by
  have hn' : freq n ≤ N := by
    have hn'' : n+1 ≤ N := mem_range.mp hn
    simpa only [freq,Nat.cast_add,Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr hn''
  have hx : x X t n^2 ≤ mode X N n t :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans (D_lower ..)
  have hz := (z_le X t N n).trans (mul_le_mul_of_nonneg_right hn' (D_nonneg ..))
  unfold modeSlope
  apply (abs_sub ..).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (x X t n))]
  unfold U cost
  rw [add_mul, mul_comm (N:ℝ), mul_assoc]
  exact add_le_add (mul_le_mul (slope_le X t N) hx (sq_nonneg _) (low_nonneg ..))
    (mul_le_mul (tail_abs_le h hs ht N) hz (abs_nonneg _) (H_nonneg h hs ht N))

theorem costSlope_le (h : X.Valid T) (hs : Compatible X T) (ht : t ∈ Ico 0 T) (N : ℕ) :
    |costSlope X N t| ≤ U X N t ^ 2 := by
  have hU := U_nonneg h hs ht N
  have hh := H_nonneg h hs ht N
  have hl : |slope X N t| ≤ U X N t :=
    (slope_le X t N).trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh))
  have h₁ : |∑ n ∈ range N, freq n * modeSlope X N n t| ≤
      U X N t * low N (x X t) (v X t) := by
    unfold low
    rw [Finset.mul_sum]
    apply (abs_sum_le_sum_abs ..).trans
    refine sum_le_sum fun n hn => ?_
    rw [abs_mul,abs_of_pos (freq_pos n),mul_left_comm (U X N t)]
    exact mul_le_mul_of_nonneg_left (modeSlope_le h hs ht hn) (freq_pos n).le
  have h₂ : |N * (tail X N t * slope X N t)| ≤ U X N t * (N * H N X.E (x X t) (v X t)) := by
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),mul_left_comm (U X N t),mul_comm (U X N t)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (tail_abs_le h hs ht N) hl (abs_nonneg _) hh)
      (Nat.cast_nonneg _)
  have htot := add_le_add h₁ h₂
  rw [← mul_add] at htot
  rw [pow_two]
  exact (abs_add_le ..).trans htot

end Kirchhoff.Sharp.Truncation

#print axioms Kirchhoff.Sharp.Truncation.U_deriv
#print axioms Kirchhoff.Sharp.Truncation.costSlope_le
