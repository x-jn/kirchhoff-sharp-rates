module

public import Kirchhoff.Sharp.Asymptotic
public import Kirchhoff.Sharp.InverseBasic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

/-!
# The matching spectral cutoff

For a cutoff equal to a positive constant times the target rate, compute
the exact limiting ratio of the spectral clock to the time left. Keeping the
constant is important for distinguishing finite from infinite spectral radius.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Filter Set
open scoped Topology

variable {γ A h : ℝ}

/-- The shift by e in the frequency weight has no effect on the leading
logarithmic coefficient. -/
theorem shifted_rate_log_ratio (hγ : γ < 1) (b : ℝ) (hA : 0 < A) :
    Tendsto (fun h => log (exp 1 + A * rate γ b h) / log (1/h))
      (𝓝[>] (0:ℝ)) (𝓝 (1/(1-γ))) := by
  have hN := (rate_tendsto hγ b).const_mul_atTop hA
  have hc : Tendsto (fun h => exp 1 / (A * rate γ b h) + 1)
      (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa only [zero_add] using (hN.const_div_atTop (exp 1)).add_const 1
  have hu := ((hc.log one_ne_zero).div_atTop log_inv_tendsto).add (rate_log_ratio hγ hA b)
  rw [zero_add] at hu
  apply hu.congr'
  filter_upwards [hN.eventually (eventually_gt_atTop 0)] with h hh
  rw [← add_div, ← Real.log_mul (by positivity) hh.ne', add_mul, div_mul_cancel₀ _ hh.ne',
    one_mul]

private theorem cutoff_power (hγ : γ < 1) (b : ℝ) (hA : 0 < A)
    (hh : 0 < h) (hl : 0 < log (1/h)) :
    (A * rate γ b h)^(γ-1) = A^(γ-1) * (h * (log (1/h)^b)⁻¹) := by
  have hu := (sub_pos.mpr hγ).ne'
  unfold rate
  rw [Real.mul_rpow hA.le (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hh.le, ← Real.rpow_mul hl.le,
    show -1 / (1-γ) * (γ-1) = 1 by field_simp; ring,
    show b / (1-γ) * (γ-1) = -b by field_simp; ring, Real.rpow_one, Real.rpow_neg hl.le]

/-- Exact limit of W(A f(h))/h, with W(x) = weight(x)/x. The exponent
of the logarithmic correction in f is forced by the cancellation here. -/
theorem weight_ratio (_hγ : 0 < γ) (hγ' : γ < 1) (b : ℝ) (hA : 0 < A) :
    Tendsto (fun h => weight γ b (A * rate γ b h) / (A * rate γ b h) / h)
      (𝓝[>] (0:ℝ)) (𝓝 (A^(γ-1) * (1/(1-γ) : ℝ)^b)) := by
  have hP := one_div_pos.mpr (sub_pos.mpr hγ')
  have ht := ((shifted_rate_log_ratio hγ' b hA).rpow_const
    (p := b) (Or.inl hP.ne')).const_mul (A^(γ-1))
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin, log_inv_tendsto.eventually (eventually_gt_atTop 0),
    ((rate_tendsto hγ' b).const_mul_atTop hA).eventually (eventually_gt_atTop 0)]
    with h hh hl hx
  have hh' : 0 < h := hh
  have hx' := log_shift_pos hx
  have hpow : (A * rate γ b h)^γ / (A * rate γ b h) = (A * rate γ b h)^(γ-1) := by
    rw [Real.rpow_sub hx, Real.rpow_one]
  unfold weight
  rw [Real.div_rpow hx'.le hl.le, mul_div_right_comm, hpow, cutoff_power hγ' b hA hh' hl]
  field_simp

#print axioms shifted_rate_log_ratio
#print axioms weight_ratio

end Kirchhoff.Sharp
