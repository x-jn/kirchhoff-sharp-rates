module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Geometric waits with arbitrary real logarithmic corrections

The lower and upper bounds on consecutive ratios hold from the first
generation. The shift depends only on the frequency ratio and the two
weight exponents. It is chosen before integer rounding or selection
of any passive frequencies.
-/

noncomputable section
namespace Kirchhoff.Sharp.Schedule

open Real Filter
open scoped Topology

/-- The unrounded physical duration, up to a common scale. -/
def duration (a γ b L : ℝ) (j : ℕ) : ℝ :=
  (a ^ (γ - 1)) ^ j * ((L + j) / L) ^ b

variable {a γ b L : ℝ}

/-- A uniform ratio window, strict at the geometric endpoints. -/
structure Good (a γ b L : ℝ) : Prop where
  growth : 1 < a
  positive : 0 < γ
  sublinear : γ < 1
  shift : 0 < L
  lower (j : ℕ) : duration a γ b L j * a ^ (γ / 2 - 1) ≤ duration a γ b L (j+1)
  upper (j : ℕ) : duration a γ b L (j+1) ≤ duration a γ b L j * a ^ ((γ - 1) / 2)

theorem duration_pos (ha : 0 < a) (hL : 0 < L) (γ b : ℝ) (j : ℕ) :
    0 < duration a γ b L j := by
  unfold duration
  positivity

theorem duration_zero (a γ b : ℝ) (hL : 0 < L) : duration a γ b L 0 = 1 := by
  simp [duration, hL.ne']

theorem duration_step (hL : 0 < L) (a γ b : ℝ) (j : ℕ) :
    duration a γ b L (j+1) = duration a γ b L j *
      (a ^ (γ - 1) * (1 + (L + j)⁻¹) ^ b) := by
  have he : (L + ((j+1:ℕ):ℝ)) / L = (L+j)/L * (1 + (L+j)⁻¹) := by
    rw [Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  rw [duration, duration, pow_succ, he, Real.mul_rpow (by positivity) (by positivity)]
  ring

/-- The proof only uses continuity at one, with no sign restriction on b. -/
theorem choose (ha : 1 < a) (hγ : 0 < γ) (hγ' : γ < 1) (b : ℝ) :
    ∃ L : ℝ, Good a γ b L := by
  have ha₀ := zero_lt_one.trans ha
  have hlo := Real.rpow_lt_rpow_of_exponent_lt ha (show γ / 2 - 1 < γ - 1 by linarith)
  have hhi := Real.rpow_lt_rpow_of_exponent_lt ha (show γ - 1 < (γ - 1) / 2 by linarith)
  have hx : Tendsto (fun x : ℝ => 1 + x⁻¹) atTop (𝓝 1) := by
    simpa only [add_zero] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_add 1
  have ht := (hx.rpow_const (p := b) (Or.inl one_ne_zero)).const_mul (a ^ (γ - 1))
  rw [Real.one_rpow, mul_one] at ht
  obtain ⟨L, h⟩ := eventually_atTop.mp (((eventually_gt_atTop (0:ℝ)).and
    (ht.eventually_const_lt hlo)).and (ht.eventually_lt_const hhi))
  have hL := (h L le_rfl).1.1
  refine ⟨L, ha, hγ, hγ', hL, ?_, ?_⟩
  · intro j
    rw [duration_step hL]
    exact mul_le_mul_of_nonneg_left
      (h (L+j) (le_add_of_nonneg_right (Nat.cast_nonneg _))).1.2.le
      (duration_pos ha₀ hL γ b j).le
  · intro j
    rw [duration_step hL]
    exact mul_le_mul_of_nonneg_left
      (h (L+j) (le_add_of_nonneg_right (Nat.cast_nonneg _))).2.le
      (duration_pos ha₀ hL γ b j).le

theorem profile_eq (ha : 0 < a) (hL : 0 < L) (γ b : ℝ) (j : ℕ) :
    a ^ j * duration a γ b L j = (a ^ j) ^ γ * (L+j) ^ b / L ^ b := by
  rw [duration, Real.rpow_pow_comm ha.le, Real.div_rpow (by positivity) hL.le,
    ← mul_assoc, mul_comm (a ^ j), ← Real.rpow_add_one (by positivity : a ^ j ≠ 0),
    sub_add_cancel, ← mul_div_assoc]

namespace Good

variable (h : Good a γ b L)
include h

theorem pos (j : ℕ) : 0 < duration a γ b L j :=
  duration_pos (zero_lt_one.trans h.growth) h.shift γ b j

theorem lower_growth : 1 < a * a ^ (γ / 2 - 1) := by
  rw [mul_comm, ← Real.rpow_add_one (zero_lt_one.trans h.growth).ne', sub_add_cancel]
  exact Real.one_lt_rpow h.growth (half_pos h.positive)

theorem contraction : a ^ ((γ - 1)/2) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg h.growth (by linarith [h.sublinear])

theorem antitone : Antitone (duration a γ b L) := by
  apply antitone_nat_of_succ_le
  intro j
  exact (h.upper j).trans (mul_le_of_le_one_right (h.pos j).le h.contraction.le)

theorem summable : Summable (duration a γ b L) := by
  have ha := zero_lt_one.trans h.growth
  have hp := Real.rpow_pos_of_pos ha ((γ - 1)/2)
  refine Summable.of_nonneg_of_le (fun j => (h.pos j).le) ?_
    (summable_geometric_of_lt_one hp.le h.contraction)
  intro j
  induction j with
  | zero => rw [pow_zero, duration_zero _ _ _ h.shift]
  | succ j ih =>
    rw [pow_succ]
    exact (h.upper j).trans (mul_le_mul_of_nonneg_right ih hp.le)

end Good

/-- A multiplicative comparison survives an arbitrary real power.
The two constants exchange roles for negative powers. -/
theorem power_bounds {l u x y : ℝ} (hl : 0 < l) (hu : 0 < u) (hy : 0 < y)
    (hlo : l * y ≤ x) (hhi : x ≤ u * y) (b : ℝ) :
    min (l ^ b) (u ^ b) * y ^ b ≤ x ^ b ∧ x ^ b ≤ max (l ^ b) (u ^ b) * y ^ b := by
  have hx := (mul_pos hl hy).trans_le hlo
  have hp := (Real.rpow_pos_of_pos hy b).le
  rw [min_mul_of_nonneg _ _ hp, max_mul_of_nonneg _ _ hp,
      ← Real.mul_rpow hl.le hy.le, ← Real.mul_rpow hu.le hy.le]
  rcases le_total 0 b with hb | hb
  · exact ⟨(min_le_left _ _).trans (Real.rpow_le_rpow (mul_pos hl hy).le hlo hb),
      (Real.rpow_le_rpow hx.le hhi hb).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos hx hhi hb),
      (Real.rpow_le_rpow_of_nonpos (mul_pos hl hy) hlo hb).trans (le_max_left _ _)⟩

end Kirchhoff.Sharp.Schedule

