module

public import Kirchhoff.Sharp.WeakTrace
public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section

/-!
# Virial above the reciprocal time scale

A high frequency contributes at most its modal energy divided by
twice its frequency. The cutoff is fixed while differentiating in
time. On a compact subinterval the modal bound dominates the entire
derivative series by a summable multiple of the initial energy.
-/

noncomputable section
namespace Kirchhoff.Sharp.Virial

open Real Set Filter Necessary
open scoped Topology

variable {X : Flow} {T t s K y : ℝ}

def high (K y : ℝ) (n : ℕ) : ℝ := if K < y * freq n then 1 else 0

def value (X : Flow) (K y t : ℝ) :=
  ∑' n, high K y n * (X.q n t * X.p n t)

def slope (X : Flow) (K y t : ℝ) :=
  ∑' n, high K y n * (X.p n t ^ 2 - X.c t * (freq n * X.q n t)^2)

private theorem term_bound (X : Flow) (hK : 0 < K) (hy : 0 < y) (n : ℕ) (t : ℝ) :
    ‖high K y n * (X.q n t * X.p n t)‖ ≤ y/(2*K) * X.e n t := by
  have he := X.e_nonneg n t
  have hn := freq_pos n
  rw [Real.norm_eq_abs,high]
  split_ifs with h
  · rw [one_mul,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    have ha : |X.q n t * X.p n t| * (2 * freq n) ≤ X.e n t := by
      rw [← abs_of_nonneg (by positivity : 0 ≤ 2 * freq n),← abs_mul,abs_le,Flow.e]
      constructor <;> linarith only [sq_nonneg (X.p n t + freq n * X.q n t),
        sq_nonneg (X.p n t - freq n * X.q n t)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h.le zero_le_two)
      (abs_nonneg _)).trans (by linarith only [mul_le_mul_of_nonneg_left ha hy.le])
  · rw [zero_mul,abs_zero]
    positivity

theorem value_bound (h : X.Valid T) (ht : t ∈ Ico 0 T) (hK : 0 < K) (hy : 0 < y) :
    |value X K y t| ≤ y/(2*K) * X.E := by
  have he := (h.energy _ ht).mul_left (y/(2*K))
  have hs := Summable.of_norm_bounded he.summable (fun n => term_bound X hK hy n t)
  rw [value,← Real.norm_eq_abs]
  apply (norm_tsum_le_tsum_norm hs.norm).trans
  apply (hs.norm.tsum_le_tsum (fun n => term_bound X hK hy n t) he.summable).trans
  rw [he.tsum_eq]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)

private theorem derivative_term (h : X.Valid T) (ht : t ∈ Ioo 0 T) (n : ℕ) :
    HasDerivAt (fun r => high K y n * (X.q n r * X.p n r))
      (high K y n * (X.p n t ^ 2 - X.c t * (freq n * X.q n t)^2)) t := by
  have hx := (h.dq n t ⟨ht.1.le,ht.2⟩).hasDerivAt (Ici_mem_nhds ht.1)
  have hp := (h.dp n t ⟨ht.1.le,ht.2⟩).hasDerivAt (Ici_mem_nhds ht.1)
  apply ((hx.fun_mul hp).const_mul (high K y n)).congr_deriv
  ring

private theorem derivative_bound (h : X.Valid T) (hs : s ∈ Ico 0 T)
    (ht : t ∈ Ioo 0 s) (n : ℕ) :
    ‖high K y n * (X.p n t ^ 2 - X.c t * (freq n * X.q n t)^2)‖ ≤
      (X.C^2 * exp (|X.b 0| + X.F s)) * X.e n 0 := by
  have hv : t ∈ Ico 0 T := ⟨ht.1.le,ht.2.trans hs.2⟩
  have hC := zero_lt_one.trans_le h.C_ge
  have hf : (|X.b 0| + X.F t)/freq n ≤ |X.b 0| + X.F s :=
    (div_le_self (add_nonneg (abs_nonneg _) (h.F_nonneg hv))
      (show 1 ≤ freq n from le_add_of_nonneg_left (Nat.cast_nonneg n))).trans
        (add_le_add_right (h.F_mono hv hs ht.2.le) _)
  have he := (h.coarse_bound n hv).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr hf) (mul_nonneg hC.le (X.e_nonneg n 0)))
  apply le_trans (b := X.C * X.e n t)
  · rw [Real.norm_eq_abs,high]
    split_ifs
    · rw [one_mul,abs_le,Flow.e,← mul_pow]
      have hs₁ := sq_nonneg (X.p n t)
      have hs₂ := sq_nonneg (freq n * X.q n t)
      constructor <;> linarith only [hs₁,mul_nonneg hC.le hs₁,mul_nonneg hC.le hs₂,
        mul_nonneg (h.c_pos hv).le hs₂,le_mul_of_one_le_left hs₁ h.C_ge,
        mul_le_mul_of_nonneg_right (h.upper t hv) hs₂]
    · rw [zero_mul,abs_zero]
      exact mul_nonneg hC.le (X.e_nonneg ..)
  · exact (mul_le_mul_of_nonneg_left he hC.le).trans_eq (by ring)

theorem derivative (h : X.Valid T) (ht : t ∈ Ioo 0 T) (hK : 0 < K) (hy : 0 < y) :
    HasDerivAt (value X K y) (slope X K y t) t := by
  obtain ⟨s,hs,hs'⟩ := exists_between ht.2
  have hst : t ∈ Ioo 0 s := ⟨ht.1,hs⟩
  have hsv : s ∈ Ico 0 T := ⟨(ht.1.trans hs).le,hs'⟩
  have he := (h.energy 0 h.zero).summable.mul_left (X.C^2 * exp (|X.b 0| + X.F s))
  have hl := (h.energy t ⟨ht.1.le,ht.2⟩).summable.mul_left (y/(2*K))
  have hv := Summable.of_norm_bounded hl (fun n => term_bound X hK hy n t)
  exact hasDerivAt_tsum_of_isPreconnected
    (g := fun n r => high K y n * (X.q n r * X.p n r))
    (g' := fun n r => high K y n * (X.p n r ^ 2 - X.c r * (freq n * X.q n r)^2))
    he isOpen_Ioo isPreconnected_Ioo
    (fun n _ hr => derivative_term h ⟨hr.1,hr.2.trans hs'⟩ n)
    (fun n _ hr => derivative_bound h hsv hr n) hst hv hst

#print axioms value_bound
#print axioms derivative

end Kirchhoff.Sharp.Virial
