module

public import Kirchhoff.Gevrey.MeanTransferRaw
public import Kirchhoff.Sharp.ScheduleSquare

@[expose] public section

/-!
# Summing the cost of the heavy generations

For label l, each generation j with J² aˡ wⱼ ≥ 1 charges exactly one
unit to the capped quadratic sum. The remaining oscillator cost is
bounded by a geometric tail, uniformly before the variation budget
is fixed.
-/

noncomputable section
namespace Kirchhoff.Gevrey.MeanTransfer.Future

open Real Finset Filter Averaging
open scoped Topology

variable {M V a W δ J : ℝ} {X : Shift} {l j : ℕ}

private theorem heavy_rotation (ha : 1 < a) (hW : 0 ≤ W)
    (hc : Path.H a J X j ≤ 2 * J^2 * a^j * X.w j) (hj : l ≤ j) :
    FarSum.freq a W l j * Path.H a J X j ≤ W * 2 * Path.H a J X l := by
  have ha₀ := zero_lt_one.trans ha
  have hl : J^2 * a^l * X.w l ≤ Path.H a J X l := Nat.le_ceil _
  calc
    _ ≤ FarSum.freq a W l j * (2 * J^2 * a^j * X.w j) :=
      mul_le_mul_of_nonneg_left hc (FarSum.freq_nonneg ha₀ hW _ _)
    _ = W * 2 * J^2 * ((a⁻¹)^(j-l) * a^j) * X.w j := by unfold FarSum.freq; ring
    _ = W * 2 * J^2 * a^l * X.w j := by rw [FarSum.shift_power ha₀ hj]
    _ ≤ W * 2 * J^2 * a^l * X.w l :=
      mul_le_mul_of_nonneg_left (X.decreasing hj) (by positivity)
    _ = W * 2 * (J^2 * a^l * X.w l) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

private def fixedCost (M V : ℝ) := |2 * M ^ 2 + 2 * M + M * V| + 1

private def rotationCost (a M W : ℝ) := 8 * M^5 * W^2 * (Path.factor a * 2)

private theorem heavy_pointwise (ha : 1 < a) (hW : 0 ≤ W)
    (hc : Path.H a J X j ≤ 2 * J^2 * a^j * X.w j)
    (hm : 1 ≤ M) (hv : 0 ≤ V) (hj : l ≤ j) (hh : 1 ≤ J^2 * a^l * X.w j) :
    generationCost M (FarSum.freq a W l j) (Path.factor a * Path.H a J X j) V 0 ≤
      fixedCost M V * min 1 ((1 * J^2 * a^l * X.w j)^2) +
        rotationCost a M W * Path.H a J X l * (a⁻¹)^(j-l) := by
  have hm' := zero_lt_one.trans_le hm
  have hr := FarSum.freq_nonneg (zero_lt_one.trans ha) hW l j
  have hf := zero_lt_one.trans_le (Path.factor_ge_one ha)
  rw [one_mul, min_eq_left (one_le_pow₀ hh), mul_one, generationCost, mul_zero, add_zero]
  apply add_le_add
  · apply (mul_le_of_le_one_right (by positivity) (min_le_left _ _)).trans
    exact (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  · calc
      _ = 8 * M ^ 5 * Path.factor a * FarSum.freq a W l j *
          (FarSum.freq a W l j * Path.H a J X j) := by ring
      _ ≤ 8 * M ^ 5 * Path.factor a * FarSum.freq a W l j * (W * 2 * Path.H a J X l) :=
        mul_le_mul_of_nonneg_left (heavy_rotation ha hW hc hj) (by positivity)
      _ = _ := by unfold rotationCost FarSum.freq; ring

/-- The width threshold is independent of V. The initial waiting scale may
depend on V and is uniform in the label and the finite set of generations. -/
theorem eventual_heavy_cost (ha : 1 < a) (hx : X.Square a) (M : ℝ)
    (hW : 0 ≤ W) (hδ : 0 < δ) :
    ∀ᶠ K : ℕ in atTop, ∀ V ≥ (0:ℝ), ∀ᶠ J : ℝ in atTop,
      (∀ j, Path.H a J X j ≤ 2 * J^2 * a^j * X.w j) → 1 ≤ M →
      ∀ (l : ℕ) (s : Finset ℕ), (∀ j ∈ s, l + K ≤ j) →
      (∀ j ∈ s, 1 ≤ J^2 * a^l * X.w j) →
      (∑ j ∈ s, generationCost M (FarSum.freq a W l j)
        (Path.factor a * Path.H a J X j) V 0) ≤ δ * Path.H a J X l := by
  have hd := half_pos hδ
  have hz : Tendsto (fun k : ℕ => rotationCost a M W * FarSum.geometric a * (a⁻¹)^k)
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (inv_pos.mpr (zero_lt_one.trans ha)).le (inv_lt_one_of_one_lt₀ ha)).const_mul
      (rotationCost a M W * FarSum.geometric a)
  filter_upwards [hz.eventually_lt_const hd] with K hK
  intro V hv
  have hA : 0 < fixedCost M V := by unfold fixedCost; positivity
  filter_upwards [hx.cap 1 zero_le_one (div_pos hd hA)] with J hcap hc hm l s hj hh
  have hH : 0 ≤ Path.H a J X l := Nat.cast_nonneg _
  have hL : J^2 * a^l * X.w l ≤ Path.H a J X l := Nat.le_ceil _
  have hM := zero_lt_one.trans_le hm
  have hf := zero_lt_one.trans_le (Path.factor_ge_one ha)
  have hB : 0 ≤ rotationCost a M W := by unfold rotationCost; positivity
  calc
    _ ≤ ∑ j ∈ s, (fixedCost M V * min 1 ((1 * J^2 * a^l * X.w j)^2) +
        rotationCost a M W * Path.H a J X l * (a⁻¹)^(j-l)) :=
      sum_le_sum fun j h => heavy_pointwise ha hW (hc j) hm hv
        ((Nat.le_add_right l K).trans (hj j h)) (hh j h)
    _ ≤ fixedCost M V * (δ/2 / fixedCost M V * (J^2 * a^l * X.w l)) +
        rotationCost a M W * Path.H a J X l * (FarSum.geometric a * (a⁻¹)^K) := by
      rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left (hcap l s) hA.le)
        (mul_le_mul_of_nonneg_left (FarSum.shifted_geometric_sum ha hj) (mul_nonneg hB hH))
    _ = δ/2 * (J^2 * a^l * X.w l) +
        (rotationCost a M W * FarSum.geometric a * (a⁻¹)^K) * Path.H a J X l := by
      rw [← mul_assoc (fixedCost M V), mul_div_cancel₀ _ hA.ne']
      ring
    _ ≤ δ / 2 * Path.H a J X l + δ / 2 * Path.H a J X l :=
      add_le_add (mul_le_mul_of_nonneg_left hL hd.le) (mul_le_mul_of_nonneg_right hK.le hH)
    _ = _ := by ring

end Kirchhoff.Gevrey.MeanTransfer.Future

#print axioms Kirchhoff.Gevrey.MeanTransfer.Future.eventual_heavy_cost
