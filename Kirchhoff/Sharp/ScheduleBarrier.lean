module

public import Kirchhoff.Sharp.ScheduleMoments
public import Kirchhoff.Sharp.ScheduleIterBoundary

@[expose] public section

/-!
# A spectral obstruction for the linear criterion

No spectrum passing the linear transfer test dominates the critical
double logarithm on the whole tail of a single geometric grid.
This is a restriction of the estimate on the passive transfer.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Gevrey Filter

namespace Schedule

variable {a L c : ℝ} {S : Shift} {φ : ℝ → ℝ}

private theorem summable_from_tail {f g : ℕ → ℝ}
    (hg : Summable g) (hf : ∀ j, 0 ≤ f j) (h : ∀ᶠ j in atTop, f j ≤ g j) :
    Summable f := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  exact (summable_nat_add_iff N).mp (Summable.of_nonneg_of_le (fun j => hf (j+N))
    (fun j => hN (j+N) (Nat.le_add_left ..)) ((summable_nat_add_iff N).mpr hg))

private theorem forced_log_summable (ha : 1 < a) (hg : S.Good a) (hw : Window a S φ)
    {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j) (hc : 0 < c)
    (h : ∀ᶠ j : ℕ in atTop, c * (a^j * f j) ≤ φ (a^j)) :
    Summable (fun j : ℕ => logFloor j * f j) := by
  obtain ⟨_,_,K,_,hK⟩ := hw 1 zero_lt_one 1 zero_lt_one
  have hs : Summable (fun j : ℕ => logFloor j * S.w j) := by
    simpa only [iterFactor, sub_self, Real.rpow_zero, mul_one] using Moments.summable ha hg 1
  apply summable_from_tail (hs.mul_left (K/c))
    (fun j => mul_nonneg (logFloor_pos _).le (hf j))
  filter_upwards [h] with j hj
  have ha₀ := pow_pos (zero_lt_one.trans ha) j
  have h₁ := hj.trans (hK j _ (one_mul (a^j)).le (one_mul (a^j)).ge).2
  rw [mul_left_comm (K/c)]
  apply mul_le_mul_of_nonneg_left _ (logFloor_pos _).le
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  apply le_of_mul_le_mul_left _ ha₀
  rw [mul_comm (f j) c, mul_left_comm (a^j) c, mul_left_comm (a^j) K]
  exact h₁

private theorem scaled_endpoint (hL : exp 1 ≤ L) :
    ∀ᶠ j : ℕ in atTop, iterWait L 1 1 j ≤ 2 * (logFloor j * iterWait L 2 1 j) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop L)] with j hj
  have hY := hL.trans (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) j))
  have hy := (exp_pos _).trans_le hY
  have hp := Real.log_pos ((Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hY)
  have hl := logFloor_scale one_le_two (show L+j ≤ 2*(j:ℝ) by linarith only [hj])
  rw [logFloor_eq hY] at hl
  rw [iterWait_one hL, iterWait_one hL, doubleWait, doubleWait, Real.rpow_one, Real.rpow_two]
  field_simp
  linarith only [hl]

/-- A fixed multiple of the grid values cannot be a lower bound from
some index onward. -/
theorem no_linear_domination (ha : 1 < a) (hg : S.Good a)
    (hw : Window a S φ) (hc : 0 < c)
    (h : ∀ᶠ j : ℕ in atTop, c * iterWeight 2 1 (a^j) ≤ φ (a^j)) : False := by
  let L := exp 1 + 1
  have hL : tower 1 < L := by
    change exp 1 < exp 1 + 1
    exact lt_add_of_pos_right _ zero_lt_one
  have hL' : exp 1 ≤ L := le_add_of_nonneg_right zero_le_one
  have hL₁ := (one_le_tower 1).trans hL.le
  have hL₀ := zero_lt_one.trans_le hL₁
  obtain ⟨d,hd,_,_,hd'⟩ := iter_weight_compare ha hL₁ one_le_two 1 zero_lt_one zero_lt_one
  have hs : Summable (fun j : ℕ => logFloor j * iterWait L 2 1 j) := by
    apply forced_log_summable ha hg hw (fun j => (iterWait_pos hL₀ 2 1 j).le) (mul_pos hc hd)
    filter_upwards [h] with j hj
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left
      (hd' j _ (one_mul (a^j)).le (one_mul (a^j)).ge).1 hc.le).trans hj
  have hh := summable_from_tail (hs.mul_left 2) (fun j => (iterWait_pos hL₀ 1 1 j).le)
    (scaled_endpoint hL')
  exact (lt_irrefl (1:ℝ)) ((iterWait_summable_iff hL).mp hh)

end Schedule

theorem Admissible.frequently_small {φ : ℝ → ℝ} (h : Admissible φ) {a c : ℝ}
    (ha : 1 < a) (hc : 0 < c) :
    ∃ᶠ j : ℕ in atTop, φ (a^j) < c * iterWeight 2 1 (a^j) := by
  obtain ⟨S,hg,hw⟩ := h a ha
  intro h'
  exact Schedule.no_linear_domination ha hg hw hc (h'.mono fun j hj => le_of_not_gt hj)

end Kirchhoff.Sharp

