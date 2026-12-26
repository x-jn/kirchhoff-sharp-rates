module

public import Kirchhoff.Sharp.ScheduleDouble

@[expose] public section

/-!
# An exact boundary for the relative-tail criterion

For an iterated logarithmic profile of exponent q ≤ 2, even an
exponentially remote cutoff leaves too much time compared with a single
duration. The obstruction is to the scalar criterion for the present
construction. It gives no nonexistence theorem for the differential
equation.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Gevrey Filter
open scoped Topology

namespace Schedule

variable {a q L c C A : ℝ} {S : Shift}

/-- The window at the single central frequency already determines the
duration profile up to fixed positive factors. -/
private theorem forced_profile (ha : 1 < a) (hw : Window a S (doubleWeight q)) :
    ∃ c > 0, ∃ C > 0, ∀ j : ℕ,
      c * doubleWait (exp 1) q j ≤ S.w j ∧ S.w j ≤ C * doubleWait (exp 1) q j := by
  obtain ⟨m, hm, M, hM, h⟩ := hw 1 zero_lt_one 1 zero_lt_one
  obtain ⟨l, hl, u, hu, h'⟩ :=
    double_weight_compare ha le_rfl q zero_lt_one zero_lt_one
  refine ⟨l/M, by positivity, u/m, by positivity, ?_⟩
  intro j
  have h₀ := (one_mul (a ^ j)).le
  have h₁ := (one_mul (a ^ j)).ge
  have hX := pow_pos (zero_lt_one.trans ha) j
  obtain ⟨h₂, h₃⟩ := h j _ h₀ h₁
  obtain ⟨h₄, h₅⟩ := h' j _ h₀ h₁
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ hM]
    apply le_of_mul_le_mul_left _ hX
    rw [mul_left_comm (a ^ j) l, mul_comm (S.w j) M, mul_left_comm (a ^ j) M]
    exact h₄.trans h₃
  · rw [div_mul_eq_mul_div, le_div_iff₀ hm]
    apply le_of_mul_le_mul_left _ hX
    rw [mul_left_comm (a ^ j) u, mul_comm (S.w j) m, mul_left_comm (a ^ j) m]
    exact h₂.trans h₅

private theorem compare_two (hL : 1 < L) (q : ℝ) (j : ℕ) :
    doubleWait L q j = doubleWait L 2 j * log (L+j) ^ (2-q) := by
  have hx := hL.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) j))
  have hX := zero_lt_one.trans hx
  have hlog := Real.log_pos hx
  rw [doubleWait, doubleWait, Real.rpow_sub hlog]
  field_simp

/-- A bound on a finite tail of the profile transfers in the same
direction to exponent two, including all q below the summability range. -/
private theorem finite_to_two (hq : q ≤ 2) (hL : 1 < L) (hc : 0 < c)
    (h : ∀ j : ℕ, c * doubleWait L q j ≤ S.w j ∧ S.w j ≤ C * doubleWait L q j)
    {l m : ℕ} (hlm : l ≤ m)
    (hS : ∀ s : Finset ℕ, (∀ j ∈ s, m ≤ j) → (∑ j ∈ s, S.w j) ≤ S.w l) :
    c * (∑' k : ℕ, doubleWait L 2 (m+k)) ≤ C * doubleWait L 2 l := by
  have hs : Summable (fun k => doubleWait L 2 (m+k)) := by
    simpa only [Nat.add_comm m] using
      (summable_nat_add_iff m).mpr (doubleWait_tail hL (show (1:ℝ) < 2 by norm_num)).1
  let K := log (L+l) ^ (2-q)
  have hll := hL.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) l))
  have hK : 0 < K := Real.rpow_pos_of_pos (Real.log_pos hll) _
  have hpoint (k : ℕ) : c * doubleWait L 2 (m+k) * K ≤ S.w (m+k) := by
    have hi := hlm.trans (Nat.le_add_right m k)
    have hlog : K ≤ log (L+↑(m+k)) ^ (2-q) :=
      Real.rpow_le_rpow (Real.log_pos hll).le
        (Real.log_le_log (zero_lt_one.trans hll) (add_le_add le_rfl (Nat.cast_le.mpr hi)))
        (sub_nonneg.mpr hq)
    apply le_trans _ (h (m+k)).1
    rw [compare_two hL q, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hlog (doubleWait_pos hL _ _).le) hc.le
  rw [← tsum_mul_left]
  apply (hs.mul_left c).tsum_le_of_sum_le
  intro s
  let f := fun k : ℕ => m+k
  have hi : Set.InjOn f (s : Set ℕ) := fun _ _ _ _ he => Nat.add_left_cancel he
  have htail := hS (s.image f) (by
    intro j hj
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hj
    exact Nat.le_add_right _ _)
  rw [Finset.sum_image hi] at htail
  apply le_of_mul_le_mul_right _ hK
  rw [Finset.sum_mul]
  apply (Finset.sum_le_sum (fun k _ => hpoint k)).trans
  apply htail.trans
  have hh := (h l).2
  rw [compare_two hL q, ← mul_assoc] at hh
  exact hh

private theorem ceiling_large (hA : 2 ≤ A) (l : ℕ) :
    l ≤ ⌈A^l⌉₊ := by
  apply (Nat.cast_le (α := ℝ)).mp
  apply le_trans _ (Nat.le_ceil _)
  have hpow := one_add_mul_sub_le_pow (show -1 ≤ A by linarith) l
  have hmul := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) l)
    (show 1 ≤ A-1 by linarith)
  linarith only [hpow, hmul]

private theorem tail_larger (hA : 1 < A) (hc : 0 < c) (C : ℝ) :
    ∀ᶠ l : ℕ in atTop, C * doubleWait (exp 1) 2 l <
      c * (∑' k : ℕ, doubleWait (exp 1) 2 (⌈A^l⌉₊+k)) := by
  let L := exp 1
  have hL : 1 < L := Real.one_lt_exp_iff.mpr zero_lt_one
  have hL₀ := zero_lt_one.trans hL
  have ha := zero_lt_one.trans hA
  let D := log (exp 1 + 2) / L + log A
  have hlog := Real.log_pos hA
  have hlog' : 0 < log (exp 1 + 2) :=
    Real.log_pos (hL.trans (lt_add_of_pos_right _ zero_lt_two))
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨_, k, hk, _, _, ht⟩ := doubleWait_tail hL (show (1:ℝ) < 2 by norm_num)
  have hy : Tendsto (fun l : ℕ => L+l) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have hg : Tendsto (fun l : ℕ => c*k*log (L+l)^(2:ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop zero_lt_two).comp (Real.tendsto_log_atTop.comp hy)).const_mul_atTop
      (mul_pos hc hk)
  filter_upwards [hg.eventually (eventually_gt_atTop (C*D))] with l hl
  let m : ℕ := ⌈A^l⌉₊
  have hx := hL.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) l))
  have hx₀ := zero_lt_one.trans hx
  have hp := Real.log_pos hx
  have hp' := Real.log_pos
    (hL.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) m)))
  have h₁ : 1 * A^l ≤ (m:ℝ) := by rw [one_mul]; exact Nat.le_ceil _
  have h₂ : (m:ℝ) ≤ 2 * A^l := by
    have hm : (m:ℝ) < A^l + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hm, one_le_pow₀ hA.le (n := l)]
  have hu : log (L+m) ≤ D * (L+l) :=
    (Gevrey.Scale.log_compare hA hL₀ zero_lt_one zero_lt_two h₁ h₂).2
  have h₃ := (ht m).1
  rw [show (1:ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, ← div_eq_mul_inv] at h₃
  change C * doubleWait L 2 l < c * (∑' i : ℕ, doubleWait L 2 (m+i))
  calc
    _ < c*k / (D * (L+l)) := by
      rw [doubleWait, ← mul_div_assoc, mul_one, div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_lt_mul_of_pos_right hl hx₀]
    _ ≤ c*k / log (L+m) := div_le_div_of_nonneg_left (by positivity) hp' hu
    _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h₃ hc.le

/-- Even a schedule adjusted within fixed multiplicative factors at
every generation cannot pass this relative-tail condition. -/
theorem double_exponent_gt (ha : 1 < a) (hg : S.Good a)
    (hw : Window a S (doubleWeight q)) : 2 < q := by
  by_contra! hq
  obtain ⟨c,hc,C,_,h⟩ := forced_profile ha hw
  obtain ⟨B,_,hb⟩ := hg.relativeTail ha 1 zero_lt_one
  have ht := S.sums.tendsto_atTop_zero.const_mul B
  rw [mul_zero] at ht
  let A := a+1
  have hA : 2 ≤ A := by unfold A; linarith
  obtain ⟨l, hl, hs⟩ := ((tail_larger (one_lt_two.trans_le hA) hc C).and
    (ht.eventually_le_const zero_lt_one)).exists
  obtain ⟨n, hn, hsum⟩ := hb l
  let m := ⌈A^l⌉₊
  have ha₀ := zero_lt_one.trans ha
  have hnm : n ≤ m := by
    apply (Nat.cast_le (α := ℝ)).mp
    calc
      _ ≤ B * (a^l * S.w l) := hn
      _ = B * S.w l * a^l := by ring
      _ ≤ a^l := mul_le_of_le_one_left (by positivity) hs
      _ ≤ A^l := pow_le_pow_left₀ ha₀.le (le_add_of_nonneg_right zero_le_one) _
      _ ≤ _ := Nat.le_ceil _
  apply hl.not_ge
  apply finite_to_two hq (Real.one_lt_exp_iff.mpr zero_lt_one) hc h (ceiling_large hA l)
  intro s hs'
  simpa only [one_mul] using hsum s (fun j hj => hnm.trans (hs' j hj))

end Schedule

/-- Exact range for the scalar admissibility criterion of this construction. -/
theorem double_admissible_iff (q : ℝ) : Admissible (doubleWeight q) ↔ 2 < q := by
  refine ⟨?_, double_admissible⟩
  intro h
  obtain ⟨S,hg,hw⟩ := h 2 one_lt_two
  exact Schedule.double_exponent_gt one_lt_two hg hw

end Kirchhoff.Sharp

