module

public import Kirchhoff.Gevrey.FarSum
public import Kirchhoff.Gevrey.Statement
public import Kirchhoff.Analysis.GaussianMajorant
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-!
# Passive moments for growing return counts

Every fixed exponential weight in the generation index is absorbed by a
strictly geometric lower bound on the return count. The ratio may be
arbitrarily close to one and need not dominate the square root of the
frequency ratio.
-/

noncomputable section

namespace Kirchhoff.Gevrey.NearWeights

open Cascade Cascade.Frequencies Terminal.GaussianMajorant Real Filter
open FarSum (profile ceilClock)
open scoped Topology

variable {a : ℝ} {L : Shift} {J r : ℝ} {H : ℕ → ℝ}

/-- Lower bound on the waits, without a restriction on the upper envelope. -/
structure Lower (a : ℝ) (L : Shift) (J : ℝ) (H : ℕ → ℝ) : Prop where
  growth : 1 < a
  shift : L.Square a
  scale : 1 ≤ J
  waits : ∀ j : ℕ, J^2 * a^j * profile L j ≤ H j

theorem lower_ceil (ha : 1 < a) (hL : L.Square a) (hJ : 1 ≤ J) :
    Lower a L J (ceilClock a J (profile L)) :=
  ⟨ha, hL, hJ, fun _ => Nat.le_ceil _⟩

theorem lower_of_clock {D : ℝ} (ha : 1 < a) (hL : L.Square a)
    (hc : FarSum.Clock a J D (profile L) H) : Lower a L J H :=
  ⟨ha, hL, hc.scale, hc.lower⟩

namespace Lower

theorem base (h : Lower a L J H) (j : ℕ) : a^j * profile L j ≤ H j := by
  have ha := zero_lt_one.trans h.growth
  have hw := FarSum.profile_pos h.shift j
  apply le_trans _ (h.waits j)
  rw [mul_assoc]
  exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ h.scale)

/-- With all the waits above the lower clock, one factor gives a uniform
smallness estimate. The other gives a summable majorant independent of J. -/
theorem decay_sq (h : Lower a L J H) (hr : 0 < r) (j : ℕ) :
    exp (-r * H j) ^ 2 ≤ exp (-r * J^2) * exp (-r * (a^j * profile L j)) := by
  have hlow : J^2 ≤ H j := by
    apply le_trans _ (h.waits j)
    rw [mul_assoc]
    exact le_mul_of_one_le_right (sq_nonneg _) ((one_le_pow₀ h.shift.growth.le).trans
      (FarSum.power_lower h.growth h.shift j))
  rw [sq]
  exact mul_le_mul
    (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hlow (neg_nonpos.mpr hr.le)))
    (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (h.base j) (neg_nonpos.mpr hr.le)))
    (exp_pos _).le (exp_pos _).le

/-- A geometric tail after paying for any polynomial in frequency.
Only the lower growth ratio of the waits is used. -/
theorem summable_moment (h : Lower a L J H) (hr : 0 < r) {Z : ℝ} (hZ : 0 < Z) :
    Summable (fun j : ℕ => Z^j * exp (-r * H j)) := by
  have hq := zero_lt_one.trans h.shift.growth
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt 1 h.shift.growth).const_mul
    (log Z - log (1/2))
  rw [mul_zero] at ht
  apply Summable.of_norm_bounded_eventually
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [ht.eventually_le_const hr] with j hj
  rw [pow_one, ← mul_div_assoc, div_le_iff₀ (pow_pos hq j)] at hj
  have hlow := (FarSum.power_lower h.growth h.shift j).trans (h.base j)
  have hz : Z^j = exp ((j:ℝ) * log Z) := by rw [exp_natCast_mul, exp_log hZ]
  have hd : (1/2:ℝ)^j = exp ((j:ℝ) * log (1/2)) := by
    rw [exp_natCast_mul, exp_log (by norm_num : (0:ℝ) < 1/2)]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hz, hd, ← exp_add, exp_le_exp]
  linarith only [hj, mul_le_mul_of_nonneg_left hlow hr.le]

theorem summable_decay (h : Lower a L J H) (hr : 0 < r) :
    Summable (fun j : ℕ => exp (-r * H j)) := by
  simpa only [one_pow, one_mul] using h.summable_moment hr zero_lt_one

end Lower

/-- The spectral envelope on all positive integer frequencies, including
the zero values off the sparse image. -/
def envelope (e : Label ↪ ℕ) (H : ℕ → ℝ) (C r : ℝ) : ℕ → ℝ :=
  fill e (fun i => C * exp (-r * H i.1))

@[simp] theorem on_label (e : Label ↪ ℕ) (H : ℕ → ℝ) (C r : ℝ) (i : Label) :
    envelope e H C r (e i) = C * exp (-r * H i.1) := fill_apply _ _ _

theorem off_label (e : Label ↪ ℕ) (H : ℕ → ℝ) (C r : ℝ) {n : ℕ}
    (hn : n ∉ Set.range e) : envelope e H C r n = 0 := fill_off _ _ hn

#print axioms Lower.decay_sq
#print axioms Lower.summable_moment
#print axioms Lower.summable_decay

end Kirchhoff.Gevrey.NearWeights
