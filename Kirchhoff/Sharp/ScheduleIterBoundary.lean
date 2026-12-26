module

public import Kirchhoff.Sharp.ScheduleIter
public import Kirchhoff.Sharp.ScheduleDoubleSquare
public import Kirchhoff.Sharp.InverseIterBoundary

@[expose] public section

/-!
# The summability boundary of the quadratic criterion

At and below the critical exponent, even the central frequencies in a
window force an infinite duration sum. No passive-transfer estimate is
needed for this direction.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Gevrey

variable {a q : ℝ} {n : ℕ} {S : Shift}

theorem Window.summable_of_lower {φ : ℝ → ℝ} (hw : Window a S φ) (ha : 1 < a)
    {f : ℕ → ℝ} (hp : ∀ j, 0 ≤ f j) {c : ℝ} (hc : 0 < c)
    (h : ∀ j : ℕ, c * (a^j * f j) ≤ φ (a^j)) :
    Summable f := by
  obtain ⟨_,_,K,_,hK⟩ := hw 1 zero_lt_one 1 zero_lt_one
  apply Summable.of_nonneg_of_le hp _ (S.sums.mul_left (K/c))
  intro j
  have ha₀ := pow_pos (zero_lt_one.trans ha) j
  have h₁ := (h j).trans (hK j _ (one_mul (a^j)).le (one_mul (a^j)).ge).2
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  apply le_of_mul_le_mul_left _ ha₀
  rw [mul_comm (f j) c, mul_left_comm (a^j) c, mul_left_comm (a^j) K]
  exact h₁

theorem Window.iter_exponent_gt (hw : Window a S (iterWeight q n))
    (ha : 1 < a) : 1 < q := by
  by_contra! hq
  let L := tower n + 1
  have hL : tower n < L := lt_add_of_pos_right _ zero_lt_one
  have hL₁ := (one_le_tower n).trans hL.le
  have hL₀ := zero_lt_one.trans_le hL₁
  obtain ⟨c, hc, _, _, h⟩ :=
    Schedule.iter_weight_compare ha hL₁ (show (1:ℝ) ≤ 1 from le_rfl) n zero_lt_one zero_lt_one
  have hs : Summable (iterWait L 1 n) := by
    apply hw.summable_of_lower ha (fun j => (iterWait_pos hL₀ 1 n j).le) hc
    intro j
    apply (h j _ (one_mul (a^j)).le (one_mul (a^j)).ge).1.trans
    have hx := pow_pos (zero_lt_one.trans ha) j
    have hy := logFloor_pos (a^j)
    apply div_le_div_of_nonneg_left hx.le (mul_pos hy (iterFactor_pos hy q n))
    exact mul_le_mul_of_nonneg_left (iterFactor_endpoint_le hq (one_le_logFloor _) n) hy.le
  exact (lt_irrefl (1:ℝ)) ((iterWait_summable_iff hL).mp hs)

theorem Window.double_exponent_gt (hw : Window a S (doubleWeight q))
    (ha : 1 < a) : 1 < q := by
  let L := exp 1 + 1
  have hL : tower 1 < L := by
    change exp 1 < exp 1 + 1
    exact lt_add_of_pos_right _ zero_lt_one
  have hL' : exp 1 ≤ L := le_add_of_nonneg_right zero_le_one
  have hL₀ := (exp_pos _).trans_le hL'
  obtain ⟨c,hc,_,_,h⟩ := Schedule.double_weight_compare ha hL' q zero_lt_one zero_lt_one
  apply (iterWait_summable_iff hL).mp
  apply hw.summable_of_lower ha (fun j => (iterWait_pos hL₀ q 1 j).le) hc
  intro j
  rw [iterWait_one hL']
  exact (h j _ (one_mul (a^j)).le (one_mul (a^j)).ge).1

theorem iter_schedule_square_iff (ha : 1 < a) (q : ℝ) (n : ℕ) :
    (∃ S : Shift, S.Square a ∧ Window a S (iterWeight q n)) ↔ 1 < q := by
  constructor
  · rintro ⟨_,_,hw⟩
    exact hw.iter_exponent_gt ha
  · intro hq
    obtain ⟨S,hg,hw,_⟩ := iter_schedule_square_exists hq n a ha
    exact ⟨S,hg,hw⟩

theorem double_schedule_square_iff (ha : 1 < a) (q : ℝ) :
    (∃ S : Shift, S.Square a ∧ Window a S (doubleWeight q)) ↔ 1 < q := by
  constructor
  · rintro ⟨_,_,hw⟩
    exact hw.double_exponent_gt ha
  · intro hq
    obtain ⟨S,hg,hw,_⟩ := double_schedule_square_exists hq a ha
    exact ⟨S,hg,hw⟩

end Kirchhoff.Sharp

