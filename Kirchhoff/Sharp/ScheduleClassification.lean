module

public import Kirchhoff.Sharp.SchedulePowerCap
public import Kirchhoff.Sharp.ScheduleBarrier

@[expose] public section

/-!
# Exact classification of the iterated logarithmic family

The linear criterion admits two ranges. The single logarithm requires
q > 1 and the double logarithm requires q > 2. There are no further
depths. The quadratic criterion admits precisely q > 1 at every depth.
All statements here concern the scalar input of the construction.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Gevrey Filter

namespace Schedule

variable {a q : ℝ} {n : ℕ}

private theorem factor_unit (q : ℝ) (n : ℕ) : iterFactor q n 1 = 1 := by
  have h : logFloor 1 = 1 := by
    rw [logFloor, max_eq_left (Real.one_lt_exp_iff.mpr zero_lt_one).le, Real.log_exp]
  induction n with
  | zero => rw [iterFactor, Real.one_rpow]
  | succ n ih => rw [iterFactor, h, ih, one_mul]

private theorem factor_one (q x : ℝ) : iterFactor q 1 x = logFloor x ^ q := by
  rw [iterFactor, iterFactor, mul_comm, ← Real.rpow_add_one (logFloor_pos x).ne', sub_add_cancel]

private theorem sublinear_factor (hq : 1 ≤ q) (n : ℕ) :
    ∀ᶠ x : ℝ in atTop, iterFactor q (n+1) x ≤ x := by
  have h := (isLittleO_log_rpow_rpow_atTop (q+n) zero_lt_one).bound zero_lt_one
  filter_upwards [h, eventually_ge_atTop (exp 1)] with x hl hx
  have hx₀ := (exp_pos _).trans_le hx
  have hlog := Real.log_pos ((Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hx)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    one_mul, Real.rpow_one] at hl
  have hs := iter_den_scale hq n (one_le_logFloor x) zero_lt_one (logFloor_pos x)
    (by simp)
  rw [factor_unit, one_mul, mul_one, logFloor_eq hx] at hs
  rw [iterFactor, logFloor_eq hx]
  exact hs.trans hl

private theorem dominate_grid (ha : 1 < a)
    (h : ∀ᶠ y : ℝ in atTop, iterFactor q n y ≤ iterFactor 2 1 y) :
    ∀ᶠ j : ℕ in atTop, 1 * iterWeight 2 1 (a^j) ≤ iterWeight q n (a^j) := by
  have ht := logFloor_tendsto.comp (tendsto_pow_atTop_atTop_of_one_lt ha)
  filter_upwards [ht.eventually h] with j hj
  have hp := logFloor_pos (a^j)
  rw [one_mul]
  exact div_le_div_of_nonneg_left (pow_nonneg (zero_lt_one.trans ha).le j)
    (mul_pos hp (iterFactor_pos hp q n)) (mul_le_mul_of_nonneg_left hj hp.le)

theorem linear_necessary {S : Shift} (ha : 1 < a) (hg : S.Good a)
    (hw : Window a S (iterWeight q n)) :
    (n = 0 ∧ 1 < q) ∨ (n = 1 ∧ 2 < q) := by
  have hq := hw.iter_exponent_gt ha
  cases n with
  | zero => exact Or.inl ⟨rfl, hq⟩
  | succ n =>
    cases n with
    | zero =>
      refine Or.inr ⟨rfl, ?_⟩
      by_contra! hq'
      apply no_linear_domination ha hg hw zero_lt_one
      apply dominate_grid ha
      exact Eventually.of_forall fun y => by
        rw [factor_one, factor_one]
        exact Real.rpow_le_rpow_of_exponent_le (one_le_logFloor _) hq'
    | succ n =>
      exfalso
      apply no_linear_domination ha hg hw zero_lt_one
      apply dominate_grid ha
      filter_upwards [logFloor_tendsto.eventually (sublinear_factor hq.le n)] with y hy
      rw [iterFactor, factor_one, Real.rpow_two, sq]
      exact mul_le_mul_of_nonneg_left hy (logFloor_pos _).le

theorem linear_double (ha : 1 < a) (hq : 2 < q) :
    ∃ S : Shift, S.Good a ∧ Window a S (iterWeight q 1) := by
  have hq' := one_lt_two.trans hq
  obtain ⟨L,hL,D,hD,S,hg,hw⟩ := normalize_double ha hq'
  have hL₁ := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hL
  refine ⟨S,double_cap ha hg hL₁ hq hD hw, iter_window ha hL₁.le hq'.le hD ?_⟩
  intro j
  rw [iterWait_one hL]
  exact hw j

end Schedule

theorem iter_schedule_linear_iff {a : ℝ} (ha : 1 < a) (q : ℝ) (n : ℕ) :
    (∃ S : Shift, S.Good a ∧ Window a S (iterWeight q n)) ↔
      (n = 0 ∧ 1 < q) ∨ (n = 1 ∧ 2 < q) := by
  constructor
  · rintro ⟨S,hg,hw⟩
    exact Schedule.linear_necessary ha hg hw
  · rintro (⟨rfl,hq⟩ | ⟨rfl,hq⟩)
    · exact Schedule.power_schedule ha hq
    · exact Schedule.linear_double ha hq

theorem iter_admissible_iff (q : ℝ) (n : ℕ) :
    Admissible (iterWeight q n) ↔ (n = 0 ∧ 1 < q) ∨ (n = 1 ∧ 2 < q) :=
  ⟨fun h => (iter_schedule_linear_iff one_lt_two q n).mp (h 2 one_lt_two),
   fun h _ ha => (iter_schedule_linear_iff ha q n).mpr h⟩

end Kirchhoff.Sharp

