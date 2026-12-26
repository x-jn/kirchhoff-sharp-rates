module

public import Kirchhoff.Sharp.ScheduleDoubleCap
public import Kirchhoff.Sharp.ScheduleIterNormalize
public import Kirchhoff.Sharp.ScheduleIterWindow

@[expose] public section

/-!
# The linear relative-tail test for the single logarithm

The clock is the shifted real power in the earlier logarithmic family.
Here its admissibility follows directly by cutting the time tail at a
geometric index.
-/

noncomputable section
namespace Kirchhoff.Sharp.Schedule

open Real Gevrey Filter

variable {a q R L D ε : ℝ} {S : Shift}

theorem iterWait_zero (hL : 0 < L) (q : ℝ) (j : ℕ) :
    iterWait L q 0 j = 1 / (L+j)^q := by
  have hx : 0 < L+j := by positivity
  rw [iterWait, iterFactor, mul_comm (L+j), ← Real.rpow_add_one hx.ne', sub_add_cancel]

private theorem power_cutoff (hL : 1 < L) (hq : 1 < q) (hR : 1 < R) (hε : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, (∑' k : ℕ, iterWait L q 0 (⌈R^l⌉₊+k)) ≤
      ε * iterWait L q 0 l := by
  have hL₀ := zero_lt_one.trans hL
  have hR₀ := zero_lt_one.trans hR
  let c := log R * (q-1)
  have hc : 0 < c := mul_pos (Real.log_pos hR) (sub_pos.mpr hq)
  obtain ⟨_,_,_,C,hC,ht⟩ := iterWait_tail (n := 0) hL hq
  have hY : Tendsto (fun l : ℕ => L + l) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have ho := (isLittleO_rpow_exp_pos_mul_atTop q hc).bound
    (show 0 < ε/(C*exp (c*L)) by positivity)
  filter_upwards [hY.eventually ho] with l hl
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hl
  have he : (R^l) ^ (1-q) = exp (c*L) / exp (c*(L+l)) := by
    rw [Real.rpow_def_of_pos (pow_pos hR₀ _), Real.log_pow, ← Real.exp_sub]
    congr 1
    unfold c
    ring
  have hle : R^l ≤ L+↑⌈R^l⌉₊ := (Nat.le_ceil _).trans (le_add_of_nonneg_left hL₀.le)
  apply (ht _).2.trans
  rw [Function.iterate_zero_apply]
  apply (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (pow_pos hR₀ _) hle (sub_nonpos.mpr hq.le)) hC.le).trans
  rw [he, iterWait_zero hL₀, ← mul_div_assoc, ← mul_div_assoc, mul_one,
    div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_comm _ _).le.trans hl

theorem power_cap {S : Shift} (ha : 1 < a) (hg : 1 < a * S.d) (hL : 1 < L)
    (hq : 1 < q) (hD : 0 < D) (hw : ∀ j, S.w j = D * iterWait L q 0 j) :
    S.Good a := by
  apply Shift.RelativeTail.good _ ha hg
  apply Shift.RelativeTail.of_eventually ha
  intro ε hε
  refine ⟨2, zero_le_two, ?_⟩
  filter_upwards [power_cutoff hL hq hg hε] with l hl
  let n : ℕ := ⌈(a * S.d)^l⌉₊
  refine ⟨n, ?_, ?_⟩
  · have h₁ := one_le_pow₀ hg.le (n := l)
    have h₂ : (n:ℝ) < (a * S.d)^l + 1 :=
      Nat.ceil_lt_add_one (zero_le_one.trans h₁)
    linarith only [h₁, h₂, Shift.geometric_floor ha hg l]
  · intro s hs
    have hsum := (iterWait_tail (n := 0) hL hq).1
    simp_rw [hw]
    rw [← Finset.mul_sum, mul_left_comm ε]
    exact mul_le_mul_of_nonneg_left
      ((sum_le_shifted hsum (fun j => (iterWait_pos (zero_lt_one.trans hL) q 0 j).le) s hs).trans hl) hD.le

theorem power_schedule (ha : 1 < a) (hq : 1 < q) :
    ∃ S : Shift, S.Good a ∧ Window a S (iterWeight q 0) := by
  obtain ⟨L,hL,D,hD,S,hg,hw⟩ := normalize_iter ha hq 0
  exact ⟨S, power_cap ha hg hL hq hD hw, iter_window ha hL.le hq.le hD hw⟩

end Kirchhoff.Sharp.Schedule

