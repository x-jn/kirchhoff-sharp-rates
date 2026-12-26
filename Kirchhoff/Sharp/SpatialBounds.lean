module

public import Kirchhoff.Sharp.Threshold
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

/-!
# Scalar estimates for the Dirichlet Gevrey correspondence

A single term in the exponential series controls all moments at a
fixed cost in radius. Conversely, the choice of an even derivative
order gives an explicit stretched exponential bound. Both estimates
work for every real order strictly greater than zero.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set
open scoped ContDiff

/-- The ordinary Roumieu estimates on the closed interval, with all
Dirichlet compatibility conditions. Derivatives at both ends are
taken from within the interval. -/
structure SpatialGevrey (s : ℝ) (f : ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ f (Icc 0 π)
  boundary : ∀ j : ℕ, iteratedDerivWithin (2*j) f (Icc 0 π) 0 = 0 ∧
    iteratedDerivWithin (2*j) f (Icc 0 π) π = 0
  bounds : ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ (k : ℕ) x, x ∈ Icc 0 π →
    |iteratedDerivWithin k f (Icc 0 π) x| ≤ C * A^k * (k.factorial:ℝ)^s

namespace Spatial

/-- A pointwise bound on the normalized sine coefficients. -/
def Decay (s r : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n, exp (r * freq n ^ (1/s:ℝ)) * |coeff f n| ≤ C

variable {s r A D x q : ℝ}

theorem moment_le (hs : 0 < s) (hr : 0 < r) (hx : 0 < x) (k : ℕ) :
    x^k ≤ ((s/r)^s)^k * (k.factorial:ℝ)^s * exp (r*x^(1/s:ℝ)) := by
  let z := r/s * x^(1/s:ℝ)
  have hz : 0 < z := by unfold z; positivity
  have he : (s/r)^s * z^s = x := by
    rw [← Real.mul_rpow (by positivity) hz.le, show s/r * z = x^(1/s:ℝ) by
      unfold z; field_simp, one_div, Real.rpow_inv_rpow hx.le hs.ne']
  have h := (div_le_iff₀ (by positivity : 0 < (k.factorial:ℝ))).mp
    (Real.pow_div_factorial_le_exp z hz.le k)
  calc
    x^k = ((s/r)^s)^k * (z^k)^s := by
      rw [← Real.rpow_pow_comm hz.le, ← mul_pow, he]
    _ ≤ ((s/r)^s)^k * (exp z * k.factorial)^s :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h hs.le) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (exp_pos z).le (by positivity), ← Real.exp_mul,
        show z*s = r*x^(1/s:ℝ) by unfold z; field_simp]
      ring

theorem summable_tail (hs : 0 < s) (hr : 0 < r) (k : ℕ) :
    Summable (fun n => freq n ^ k * exp (-(r * freq n ^ (1/s:ℝ)))) := by
  have hp : Summable (fun n => 1 / freq n ^ 2) := by
    simpa only [freq, Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  let C := ((s/r)^s)^(k+2) * ((k+2).factorial:ℝ)^s
  apply Summable.of_nonneg_of_le (fun n => by have := freq_pos n; positivity) _ (hp.mul_left C)
  intro n
  have hn := freq_pos n
  have h := moment_le hs hr hn (k+2)
  change freq n ^ k * exp (-(r * freq n ^ (1/s:ℝ))) ≤ C * (1 / freq n ^ 2)
  rw [exp_neg, ← div_eq_mul_inv, ← mul_div_assoc, mul_one,
    div_le_div_iff₀ (exp_pos _) (by positivity), ← pow_add]
  exact h

/-- Choose the largest even integer below a scaled fractional power.
The loss of two orders contributes the fixed factor exp(2). -/
theorem optimize_even (hs : 0 < s) (hA : 0 < A) (hD : 0 < D)
    (hx : 0 < x) (hq : 0 ≤ q)
    (h : ∀ j : ℕ, x^(2*j) * q ≤ D * A^(2*j) * ((2*j).factorial:ℝ)^s) :
    exp (((A * exp 1)⁻¹)^(1/s:ℝ) * x^(1/s:ℝ)) * q ≤ D * exp 2 := by
  let z := ((A * exp 1)⁻¹)^(1/s:ℝ) * x^(1/s:ℝ)
  let j := ⌊z/2⌋₊
  let k := 2*j
  have hz : 0 < z := by unfold z; positivity
  have hk : (k:ℝ) ≤ z := by
    unfold k j
    push_cast
    linarith only [Nat.floor_le (by positivity : 0 ≤ z/2)]
  have hk' : z ≤ (k:ℝ) + 2 := by
    unfold k j
    push_cast
    linarith only [Nat.lt_floor_add_one (z/2)]
  have hpow : A * (k:ℝ)^s ≤ x * exp (-1) := by
    apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hk hs.le) hA.le).trans_eq
    unfold z
    rw [Real.mul_rpow (by positivity) (by positivity), one_div,
      Real.rpow_inv_rpow (by positivity) hs.ne', Real.rpow_inv_rpow hx.le hs.ne', exp_neg]
    field_simp
  have hfac : (k.factorial:ℝ)^s ≤ ((k:ℝ)^s)^k := by
    rw [Real.rpow_pow_comm (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.factorial_le_pow k) hs.le
  have hsmall : q ≤ D * exp (-(k:ℝ)) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < x^k)
    calc
      _ ≤ D * A^k * (k.factorial:ℝ)^s := h j
      _ ≤ D * A^k * ((k:ℝ)^s)^k := mul_le_mul_of_nonneg_left hfac (by positivity)
      _ = D * (A * (k:ℝ)^s)^k := by rw [mul_pow, mul_assoc]
      _ ≤ D * (x * exp (-1))^k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hpow k) hD.le
      _ = _ := by rw [mul_pow, ← exp_natCast_mul, mul_neg_one]; ring
  apply (mul_le_mul (exp_le_exp.mpr hk') hsmall hq (exp_pos _).le).trans_eq
  rw [exp_add, exp_neg]
  field_simp

#print axioms moment_le
#print axioms summable_tail
#print axioms optimize_even

end Spatial
end Kirchhoff.Sharp
