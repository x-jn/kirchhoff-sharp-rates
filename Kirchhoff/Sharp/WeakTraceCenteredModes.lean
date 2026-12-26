module

public import Kirchhoff.Sharp.WeakTraceModes

@[expose] public section

/-!
# Comparison at a constant reference stiffness on a subinterval

The energy of an oscillator measured at stiffness L grows or decreases
at a logarithmic rate bounded by its frequency times |c-L|/√L. The
endpoints carry a common factor L when one returns to unit stiffness.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Necessary

variable {T t s L ω : ℝ} {X : Flow}

private theorem monotone_factor {f g : ℝ → ℝ} {A : ℝ}
    (ht : t ≤ s)
    (hd : ∀ r ∈ Icc t s, HasDerivWithinAt f (g r) (Icc t s) r)
    (hp : ∀ r ∈ Icc t s, 0 ≤ A * f r + g r) :
    f t ≤ exp (A * (s-t)) * f s := by
  have hd' (r : ℝ) (hr : r ∈ Icc t s) :
      HasDerivWithinAt (fun v => exp (A*v) * f v)
        (exp (A*r) * (A * f r + g r)) (Icc t s) r := by
    apply (((hasDerivAt_id' r).const_mul A).exp.hasDerivWithinAt.mul (hd _ hr)).congr_deriv
    ring
  have hm : MonotoneOn (fun v => exp (A*v) * f v) (Icc t s) :=
    monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun r => exp (A*r) * (A * f r + g r)) (convex_Icc ..)
      (fun _ hr => (hd' _ hr).continuousWithinAt)
      (fun _ hr => (hd' _ (interior_subset hr)).mono interior_subset)
      (fun _ hr => mul_nonneg (exp_pos _).le (hp _ (interior_subset hr)))
  apply (mul_le_mul_iff_right₀ (exp_pos (A*t))).mp
  rw [← mul_assoc, ← Real.exp_add, show A*t + A*(s-t) = A*s by ring]
  exact hm (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht

private theorem centered_bound {c x y : ℝ} (hL : 1 ≤ L) (hc : |c-L| ≤ ω * √L) :
    |(L-c)*(2*x*y)| ≤ ω * (y^2 + L*x^2) := by
  have hL' := zero_lt_one.trans_le hL
  have hω := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hc) (sqrt_pos.mpr hL')
  have hs : √L * |2*x*y| ≤ y^2 + L*x^2 := by
    rw [← abs_of_nonneg (sqrt_nonneg L),← abs_mul,abs_le]
    have he : (√L*x)^2 = L*x^2 := by rw [mul_pow,sq_sqrt hL'.le]
    constructor <;> linarith only [he,sq_nonneg (y-√L*x),sq_nonneg (y+√L*x)]
  rw [abs_mul,abs_sub_comm L c]
  refine (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hs hω

theorem centered_compare (h : X.Valid T) (hL : 1 ≤ L)
    (ht : t ∈ Ico 0 T) (hs : s ∈ Ico t T) (hc : ∀ r ∈ Icc t s, |X.c r - L| ≤ ω * √L)
    (n : ℕ) :
    X.e n t ≤ exp (ω * freq n * (s-t)) * (L * X.e n s) ∧
    X.e n s ≤ exp (ω * freq n * (s-t)) * (L * X.e n t) := by
  let A := ω * freq n
  let f := fun r => X.p n r^2 + L * (freq n * X.q n r)^2
  let g := fun r => freq n * ((L-X.c r) * (2 * (freq n * X.q n r) * X.p n r))
  have hd (r : ℝ) (hr : r ∈ Icc t s) : HasDerivWithinAt f (g r) (Icc t s) r := by
    have hr' : r ∈ Ico 0 T := ⟨ht.1.trans hr.1,hr.2.trans_lt hs.2⟩
    have hsub : Icc t s ⊆ Ici 0 := fun _ h₁ => ht.1.trans h₁.1
    apply ((((h.dp n _ hr').fun_pow 2).fun_add
      ((((h.dq n _ hr').const_mul (freq n)).fun_pow 2).const_mul L)).mono hsub).congr_deriv
    unfold g
    push_cast
    ring
  have hp (r : ℝ) (hr : r ∈ Icc t s) : |g r| ≤ A * f r := by
    unfold A g f
    rw [abs_mul,abs_of_pos (freq_pos n),mul_comm ω, mul_assoc (freq n) ω]
    exact mul_le_mul_of_nonneg_left (centered_bound hL (hc _ hr)) (freq_pos n).le
  have hb (r : ℝ) : X.e n r ≤ f r ∧ f r ≤ L * X.e n r := by
    unfold f Flow.e
    rw [← mul_pow]
    constructor <;> linarith only [le_mul_of_one_le_left (sq_nonneg (X.p n r)) hL,
      le_mul_of_one_le_left (sq_nonneg (freq n * X.q n r)) hL]
  have hback : f t ≤ exp (A*(s-t)) * f s :=
    monotone_factor hs.1 hd (fun r hr => by linarith only [(abs_le.mp (hp _ hr)).1])
  have hforw : -f t ≤ exp (-A*(s-t)) * -f s :=
    monotone_factor (f := fun r => -f r) (g := fun r => -g r) hs.1
      (fun r hr => (hd _ hr).neg) (fun r hr => by linarith only [(abs_le.mp (hp _ hr)).2])
  rw [neg_mul,Real.exp_neg,mul_neg,neg_le_neg_iff,inv_mul_le_iff₀ (exp_pos _)] at hforw
  exact ⟨((hb t).1.trans hback).trans (mul_le_mul_of_nonneg_left (hb s).2 (exp_pos _).le),
    ((hb s).1.trans hforw).trans (mul_le_mul_of_nonneg_left (hb t).2 (exp_pos _).le)⟩

end Kirchhoff.Sharp

#print axioms Kirchhoff.Sharp.centered_compare
