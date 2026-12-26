module

public import Kirchhoff.Gevrey.Necessary

@[expose] public section

/-!
# A quartic correction for a pair of modes

The phase variables are the skew energy and the product of the position
and velocity, in the same normalization as the action. The correction
involves only the sum of the two frequencies. In particular coincident
frequencies cause no exceptional terms.
-/

noncomputable section
namespace Kirchhoff.Sharp.Quartic

open Real Set Filter Necessary
open scoped Topology

variable {X : Flow} {T t : ℝ}

def a (X : Flow) (n : ℕ) (t : ℝ) := X.tilt n t / √(X.c t)
def b (X : Flow) (n : ℕ) (t : ℝ) := 2 * freq n * (X.q n t * X.p n t)

def kernel (n m : ℕ) := freq n * freq m / (freq n + freq m)

def oscillation (X : Flow) (n m : ℕ) (t : ℝ) :=
  a X n t * a X m t - b X n t * b X m t

def correction (X : Flow) (n m : ℕ) (t : ℝ) :=
  oscillation X n m t / (8 * X.c t * √(X.c t))

def remainder (X : Flow) (n m : ℕ) (t : ℝ) :=
  (3 * oscillation X n m t + X.D n t * a X m t + a X n t * X.D m t) /
    (16 * X.c t ^ 2 * √(X.c t))

theorem action_nonneg (h : X.Valid T) (ht : t ∈ Ico 0 T) (n : ℕ) :
    0 ≤ X.D n t :=
  div_nonneg ((X.e_nonneg n _).trans (h.e_le_y n ht)) (sqrt_nonneg _)

theorem phase_sq (h : X.Valid T) (ht : t ∈ Ico 0 T) (n : ℕ) :
    a X n t ^ 2 + b X n t ^ 2 = X.D n t ^ 2 := by
  have hc := h.c_pos ht
  rw [a,b,Flow.D,Flow.tilt,Flow.y,div_pow,div_pow,Real.sq_sqrt hc.le]
  field_simp
  ring

theorem abs_a (h : X.Valid T) (ht : t ∈ Ico 0 T) (n : ℕ) :
    |a X n t| ≤ X.D n t := by
  rw [← sq_le_sq₀ (abs_nonneg _) (action_nonneg h ht n),sq_abs,← phase_sq h ht]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem abs_b (h : X.Valid T) (ht : t ∈ Ico 0 T) (n : ℕ) :
    |b X n t| ≤ X.D n t := by
  rw [← sq_le_sq₀ (abs_nonneg _) (action_nonneg h ht n),sq_abs,← phase_sq h ht]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem abs_oscillation (h : X.Valid T) (ht : t ∈ Ico 0 T) (n m : ℕ) :
    |oscillation X n m t| ≤ 2 * (X.D n t * X.D m t) := by
  apply (abs_sub ..).trans
  rw [abs_mul,abs_mul,two_mul]
  exact add_le_add
    (mul_le_mul (abs_a h ht _) (abs_a h ht _) (abs_nonneg _) (action_nonneg h ht _))
    (mul_le_mul (abs_b h ht _) (abs_b h ht _) (abs_nonneg _) (action_nonneg h ht _))

theorem abs_correction (h : X.Valid T) (ht : t ∈ Ico 0 T) (n m : ℕ) :
    |correction X n m t| ≤ X.D n t * X.D m t := by
  have hc := h.c_pos ht
  have hd := mul_nonneg (action_nonneg h ht n) (action_nonneg h ht m)
  have hl : 2 ≤ 8 * X.c t * √(X.c t) :=
    (show (2:ℝ) ≤ 8 by norm_num).trans
      ((le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 8) (h.lower _ ht)).trans
        (le_mul_of_one_le_right (by positivity) (h.sqrt_ge ht)))
  rw [correction,abs_div,abs_of_pos (by positivity : 0 < 8 * X.c t * √(X.c t)),
    div_le_iff₀ (by positivity),mul_comm (X.D n t * X.D m t)]
  exact (abs_oscillation h ht n m).trans (mul_le_mul_of_nonneg_right hl hd)

theorem abs_remainder (h : X.Valid T) (ht : t ∈ Ico 0 T) (n m : ℕ) :
    |remainder X n m t| ≤ X.D n t * X.D m t := by
  have hc := h.c_pos ht
  have hn := action_nonneg h ht n
  have hm := action_nonneg h ht m
  have hl : 8 ≤ 16 * X.c t ^ 2 * √(X.c t) :=
    (show (8:ℝ) ≤ 16 by norm_num).trans
      ((le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 16) (one_le_pow₀ (h.lower _ ht))).trans
        (le_mul_of_one_le_right (by positivity) (h.sqrt_ge ht)))
  rw [remainder,abs_div,abs_of_pos (by positivity : 0 < 16 * X.c t ^ 2 * √(X.c t)),
    div_le_iff₀ (by positivity),mul_comm (X.D n t * X.D m t)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hl (mul_nonneg hn hm))
  apply (abs_add_le ..).trans
  apply (add_le_add (abs_add_le ..) le_rfl).trans
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3),
    abs_of_nonneg hn,abs_of_nonneg hm]
  linarith only [abs_oscillation h ht n m, mul_le_mul_of_nonneg_left (abs_a h ht m) hn,
    mul_le_mul_of_nonneg_right (abs_a h ht n) hm]

theorem a_deriv (h : X.Valid T) (ht : t ∈ Ico 0 T) (n : ℕ) :
    HasDerivWithinAt (a X n)
      (-(2*√(X.c t)*freq n*b X n t) - X.z t/(2*X.c t)*X.D n t) (Ici 0) t := by
  have hc := h.c_pos ht
  have ht' := ((h.dp n _ ht).fun_pow 2).fun_sub
    (((h.dc _ ht).mul_const (freq n ^ 2)).mul ((h.dq n _ ht).fun_pow 2))
  apply (ht'.div ((h.dc _ ht).sqrt hc.ne') (Real.sqrt_pos_of_pos hc).ne').congr_deriv
  simp only [b,Flow.D,Flow.y,Pi.mul_apply]
  push_cast
  field_simp
  simp only [Real.sq_sqrt hc.le]
  ring

theorem b_deriv (h : X.Valid T) (ht : t ∈ Ico 0 T) (n : ℕ) :
    HasDerivWithinAt (b X n) (2*√(X.c t)*freq n*a X n t) (Ici 0) t := by
  have hc := h.c_pos ht
  apply (((h.dq n _ ht).fun_mul (h.dp n _ ht)).const_mul (2*freq n)).congr_deriv
  unfold a Flow.tilt
  field_simp
  ring

theorem pair_deriv (h : X.Valid T) (ht : t ∈ Ico 0 T) (n m : ℕ) :
    HasDerivWithinAt (fun t => kernel n m * correction X n m t)
      (-(1/(4*X.c t))*((freq n * b X n t)*(freq m * a X m t) +
        (freq n * a X n t)*(freq m * b X m t)) -
          X.z t * (kernel n m * remainder X n m t)) (Ici 0) t := by
  have hc := h.c_pos ht
  have hf := add_pos (freq_pos n) (freq_pos m)
  have h₁ := ((a_deriv h ht n).fun_mul (a_deriv h ht m)).fun_sub
    ((b_deriv h ht n).fun_mul (b_deriv h ht m))
  have h₂ := ((h.dc _ ht).const_mul 8).fun_mul ((h.dc _ ht).sqrt hc.ne')
  apply ((h₁.div h₂ (by change 8 * X.c t * √(X.c t) ≠ 0; positivity)).const_mul
    (kernel n m)).congr_deriv
  unfold kernel remainder oscillation
  field_simp
  simp only [Real.sq_sqrt hc.le]
  ring

#print axioms phase_sq
#print axioms abs_remainder
#print axioms pair_deriv

end Kirchhoff.Sharp.Quartic
