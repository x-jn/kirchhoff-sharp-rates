module

public import Kirchhoff.Sharp.InverseIterTail
public import Kirchhoff.Sharp.InverseIterWeight
public import Kirchhoff.Sharp.AsymptoticEffective
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

/-!
# Exact tail normalization for iterated logarithms

The primitive gives the exact continuous tail beyond the tower cutoff.
The endpoint term in the adjusted spectral clock is negligible at
every finite depth, including the first logarithm.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter MeasureTheory Necessary
open scoped Topology

variable {q x : ℝ} {n : ℕ}

theorem iterWeight_factor (q : ℝ) (n : ℕ) (x : ℝ) :
    iterWeight q n x = x / iterFactor q (n+1) x := by
  rw [iterWeight, iterFactor]

theorem iterWeight_tail_exact (hq : 1 < q) (hx : tower (n+1) < x) :
    continuousTail (iterWeight q n) x = 1 / (q-1) * (log^[n+1] x) ^ (1-q) := by
  have hd (y : ℝ) (hy : y ∈ Ici x) :
      HasDerivAt (fun z => -(1 / (q-1) * (log^[n+1] z) ^ (1-q)))
        (iterWeight q n y / y^2) y := by
    have hy' := ((one_pos.trans_le (one_le_tower _)).trans hx).trans_le hy
    have hf := iterFactor_pos hy' q (n+1)
    apply (iter_primitive_deriv hq (hx.trans_le hy)).congr_deriv
    rw [iterWeight_factor]
    field_simp
  have ht : Tendsto (fun z => -(1 / (q-1) * (log^[n+1] z) ^ (1-q))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, neg_sub, mul_zero, neg_zero] using
      (((tendsto_rpow_neg_atTop (sub_pos.mpr hq)).comp
        (iterated_log_tendsto tendsto_id (n+1))).const_mul (1/(q-1))).neg
  have hp (y : ℝ) (hy : y ∈ Ioi x) : 0 ≤ iterWeight q n y / y^2 :=
    div_nonneg (iterWeight_pos (((one_pos.trans_le (one_le_tower _)).trans hx).trans hy) q n).le
      (sq_nonneg _)
  rw [continuousTail, integral_Ioi_of_hasDerivAt_of_nonneg' hd hp ht, zero_sub, neg_neg]

private theorem factor_product (hx : tower n < x) (q : ℝ) :
    iterFactor q n x = (log^[n] x) ^ (q-1) * iterFactor 1 n x := by
  induction n generalizing x with
  | zero => simp [iterFactor]
  | succ n ih =>
    rw [iterFactor, iterFactor, logFloor_eq (tower_step hx).1.le,
      ih (tower_step hx).2, Function.iterate_succ_apply, mul_left_comm]

theorem iterFactor_one_le_of_one_le (hx : 1 ≤ x) (hq : 1 ≤ q) (n : ℕ) :
    1 ≤ iterFactor q n x := by
  induction n generalizing x with
  | zero => exact Real.one_le_rpow hx (sub_nonneg.mpr hq)
  | succ n ih =>
    rw [iterFactor]
    exact one_le_mul_of_one_le_of_one_le (one_le_logFloor _) (ih (one_le_logFloor _))

theorem iterWeight_cost_limit (hq : 1 < q) (n : ℕ) :
    Tendsto (fun x => costTail (fun y => y * iterWeight q n y) x *
      (log^[n+1] x)^(q-1)) atTop (𝓝 (2 / (q-1))) := by
  have hf : Tendsto (fun x => iterFactor 1 (n+1) x) atTop atTop := by
    apply tendsto_atTop_mono' _ _ Real.tendsto_log_atTop
    filter_upwards [eventually_ge_atTop (exp 1)] with x hx
    rw [iterFactor, ← logFloor_eq hx]
    exact le_mul_of_one_le_right (logFloor_pos _).le
      (iterFactor_one_le_of_one_le (one_le_logFloor _) le_rfl n)
  have ht := (tendsto_const_nhds (x := (2 / (q-1) : ℝ))).sub hf.inv_tendsto_atTop
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (tower (n+1))] with x hx
  have hp := (one_pos.trans_le (one_le_tower _)).trans hx
  have hl := one_pos.trans (iter_log_one_lt hx)
  have hf₁ := iterFactor_pos hp 1 (n+1)
  have hpow := Real.rpow_pos_of_pos hl (q-1)
  simp only [Pi.inv_apply]
  rw [costTail_spectral _ hp, iterWeight_tail_exact hq hx, iterWeight_factor q n x,
    factor_product hx q, show 1-q = -(q-1) by ring, Real.rpow_neg hl.le]
  field_simp

#print axioms iterWeight_tail_exact
#print axioms iterWeight_cost_limit

end Kirchhoff.Sharp
