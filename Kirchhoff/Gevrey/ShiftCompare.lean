module

public import Kirchhoff.Gevrey.Shift

@[expose] public section

/-!
# Spectral weight on each geometric frequency window

A fixed power of the shifted logarithm produces the same scale as
the generation profile. The comparison permits a bounded rounding
factor, uniformly over the entire positive spectrum.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Scale

open Real
open FarSum (profile)

variable {a U V x : ℝ} {j : ℕ}

def phi (p x : ℝ) := x / log (exp 1 + x) ^ p

/-- Comparison of log(e+x) with the shifted generation number. -/
theorem log_compare {L : ℝ} (ha : 1 < a) (hL : 0 < L) (hV : 0 < V) (hU : 0 < U)
    (hl : V * a^j ≤ x) (hu : x ≤ U * a^j) :
    L+j ≤ (L + (1+|log V|)/log a) * log (exp 1 + x) ∧
    log (exp 1 + x) ≤ (log (exp 1 + U) / L + log a) * (L+j) := by
  have ha' := zero_lt_one.trans ha
  have hx := (mul_pos hV (pow_pos ha' j)).trans_le hl
  have hlog := Real.log_pos ha
  have hZ : 1 ≤ log (exp 1 + x) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      (le_add_of_nonneg_right hx.le)
  have hU' : 1 ≤ log (exp 1 + U) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      (le_add_of_nonneg_right hU.le)
  constructor
  · have hv := Real.log_le_log (mul_pos hV (pow_pos ha' j))
      (hl.trans (le_add_of_nonneg_left (Real.exp_pos 1).le))
    rw [Real.log_mul hV.ne' (by positivity), Real.log_pow] at hv
    rw [add_mul]
    apply add_le_add (le_mul_of_one_le_right hL.le hZ)
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog]
    linarith only [hv, neg_le_abs (log V), le_mul_of_one_le_right (abs_nonneg (log V)) hZ]
  · have hw : exp 1 + x ≤ (exp 1 + U) * a^j := by
      rw [add_mul]
      exact add_le_add (le_mul_of_one_le_right (Real.exp_pos _).le (one_le_pow₀ ha.le)) hu
    have hv := Real.log_le_log (by positivity) hw
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hv
    rw [add_mul, mul_add, div_mul_cancel₀ _ hL.ne']
    linarith only [hv, mul_nonneg (div_nonneg (zero_le_one.trans hU') hL.le)
      (Nat.cast_nonneg (α := ℝ) j), mul_pos hlog hL]

#print axioms log_compare

end Kirchhoff.Gevrey.Scale
