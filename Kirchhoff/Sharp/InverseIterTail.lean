module

public import Kirchhoff.Sharp.ScheduleIterDefs
public import Kirchhoff.Sharp.InverseIterated
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A tail formula at every finite logarithmic depth

The floor disappears above the tower threshold. At that point the
primitive and its derivative are related recursively by the chain rule.
Telescoping the mean value inequalities leaves at most one extra wait,
uniformly controlled by the primitive scale.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter
open scoped Topology

variable {n : ℕ} {L q x y : ℝ}

theorem tower_step (hx : tower (n+1) < x) :
    exp 1 < x ∧ tower n < log x := by
  rw [tower] at hx
  exact ⟨(exp_le_exp.mpr (one_le_tower n)).trans_lt hx,
    (lt_log_iff_exp_lt ((exp_pos _).trans hx)).mpr hx⟩

theorem iter_floor_eq (hx : tower n < x) : logFloor^[n] x = log^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      logFloor_eq (tower_step hx).1.le, ih (tower_step hx).2]

theorem iter_log_one_lt (hx : tower n < x) : 1 < log^[n] x := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih (tower_step hx).2

private theorem factor_increases (hq : 1 ≤ q) (hx : 0 < x) (hxy : x ≤ y) (n : ℕ) :
    iterFactor q n x ≤ iterFactor q n y := by
  induction n generalizing x y with
  | zero => exact Real.rpow_le_rpow hx.le hxy (sub_nonneg.mpr hq)
  | succ n ih =>
    rw [iterFactor, iterFactor]
    exact mul_le_mul (logFloor_mono hxy) (ih (logFloor_pos _) (logFloor_mono hxy))
      (iterFactor_pos (logFloor_pos _) q n).le (logFloor_pos _).le

private theorem factor_cancellation (hx : tower n < x) (q : ℝ) :
    1 ≤ (log^[n] x) ^ (1-q) * iterFactor q n x := by
  induction n generalizing x with
  | zero =>
    have hx' := (one_pos.trans_le (one_le_tower 0)).trans hx
    rw [Function.iterate_zero_apply, iterFactor, ← Real.rpow_add hx',
      show 1-q+(q-1) = 0 by ring, Real.rpow_zero]
  | succ n ih =>
    obtain ⟨h₁, h₂⟩ := tower_step hx
    rw [Function.iterate_succ_apply, iterFactor, logFloor_eq h₁.le, mul_left_comm]
    exact one_le_mul_of_one_le_of_one_le ((one_le_tower n).trans h₂.le) (ih h₂)

private def iterPrimitive (q : ℝ) (n : ℕ) (x : ℝ) :=
  1 / (q-1) * (log^[n] x) ^ (1-q)

private theorem iter_derivative (hq : 1 < q) (hx : tower n < x) :
    HasDerivAt (iterPrimitive q n) (-(1 / (x * iterFactor q n x))) x := by
  induction n generalizing x with
  | zero =>
    have hx' := (one_pos.trans_le (one_le_tower 0)).trans hx
    have hd := sub_pos.mpr hq
    apply ((Real.hasDerivAt_rpow_const (x := x) (p := 1-q)
      (Or.inl hx'.ne')).const_mul (1/(q-1))).congr_deriv
    rw [show 1-q-1 = -q by ring, Real.rpow_neg hx'.le, iterFactor,
      Real.rpow_sub hx', Real.rpow_one]
    field_simp
    ring
  | succ n ih =>
    obtain ⟨h₁, h₂⟩ := tower_step hx
    have hx' := (exp_pos _).trans h₁
    have he : iterPrimitive q (n+1) = (iterPrimitive q n) ∘ log := by
      funext z
      rw [iterPrimitive, Function.iterate_succ_apply]
      rfl
    rw [he, iterFactor, logFloor_eq h₁.le]
    apply ((ih h₂).comp x (Real.hasDerivAt_log hx'.ne')).congr_deriv
    simp only [one_div, mul_inv_rev, neg_mul]

theorem iter_primitive_deriv (hq : 1 < q) (hx : tower n < x) :
    HasDerivAt (fun y => -(1 / (q-1) * (log^[n] y) ^ (1-q))) (1 / (x * iterFactor q n x)) x := by
  have h := (iter_derivative hq hx).neg
  rw [neg_neg] at h
  exact h

private theorem iter_step (hL : tower n < L) (hq : 1 < q) (j : ℕ) :
    iterWait L q n (j+1) ≤ iterPrimitive q n (L+j) - iterPrimitive q n (L+↑(j+1)) ∧
    iterPrimitive q n (L+j) - iterPrimitive q n (L+↑(j+1)) ≤ iterWait L q n j := by
  have hx := hL.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) j))
  have hd : L + (↑(j+1) : ℝ) - (L+j) = 1 := by push_cast; ring
  obtain ⟨z, hz, h⟩ := exists_hasDerivAt_eq_slope (iterPrimitive q n)
    (fun x => -(1 / (x * iterFactor q n x)))
    (show L+j < L+(↑(j+1):ℝ) by linarith only [hd])
    (fun _ ht => (iter_derivative hq (hx.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun _ ht => iter_derivative hq (hx.trans ht.1))
  rw [hd, div_one, ← neg_inj, neg_neg, neg_sub] at h
  rw [← h]
  have mono {x y : ℝ} (hx : tower n < x) (hxy : x ≤ y) :
      1 / (y * iterFactor q n y) ≤ 1 / (x * iterFactor q n x) := by
    have hx' := (one_pos.trans_le (one_le_tower n)).trans hx
    have hf := iterFactor_pos hx' q n
    exact one_div_le_one_div_of_le (mul_pos hx' hf)
      (mul_le_mul hxy (factor_increases hq.le hx' hxy n) hf.le (hx'.le.trans hxy))
  exact ⟨mono (hx.trans hz.1) hz.2.le, mono hx hz.1.le⟩

private theorem iter_differences (hL : tower n < L) (hq : 1 < q) (j : ℕ) :
    HasSum (fun k : ℕ =>
      iterPrimitive q n (L + ↑(j+k)) - iterPrimitive q n (L + ↑(j+(k+1))))
      (iterPrimitive q n (L+j)) := by
  have hL' := (one_pos.trans_le (one_le_tower n)).trans hL
  have h₀ (k : ℕ) :
      0 ≤ iterPrimitive q n (L + ↑(j+k)) - iterPrimitive q n (L + ↑(j+(k+1))) :=
    (iterWait_pos hL' q n (j+k+1)).le.trans (iter_step hL hq (j+k)).1
  have ht : Tendsto (fun k : ℕ => L + (↑(j+k) : ℝ)) atTop atTop := by
    simp_rw [Nat.cast_add, ← add_assoc]
    exact tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have hp : Tendsto (fun k : ℕ => iterPrimitive q n (L + ↑(j+k))) atTop (𝓝 0) := by
    simpa only [iterPrimitive, Function.comp_def, neg_sub, mul_zero] using
      ((tendsto_rpow_neg_atTop (sub_pos.mpr hq)).comp
        (iterated_log_tendsto ht n)).const_mul (1/(q-1))
  apply (hasSum_iff_tendsto_nat_of_nonneg h₀ _).mpr
  simp_rw [Finset.sum_range_sub' (fun k : ℕ => iterPrimitive q n (L + ↑(j+k))), Nat.add_zero]
  simpa only [sub_zero] using hp.const_sub (iterPrimitive q n (L+j))

private theorem iter_shifted_tail (hL : tower n < L) (hq : 1 < q) (j : ℕ) :
    Summable (fun k : ℕ => iterWait L q n (j+k)) ∧
    iterPrimitive q n (L+j) ≤ ∑' k : ℕ, iterWait L q n (j+k) ∧
    (∑' k : ℕ, iterWait L q n (j+k)) ≤ iterWait L q n j + iterPrimitive q n (L+j) := by
  have hL' := (one_pos.trans_le (one_le_tower n)).trans hL
  have h := iter_differences hL hq j
  have hs : Summable (fun k : ℕ => iterWait L q n (j+(k+1))) :=
    Summable.of_nonneg_of_le (fun _ => (iterWait_pos hL' q n _).le)
      (fun k => (iter_step hL hq (j+k)).1) h.summable
  have hw : Summable (fun k : ℕ => iterWait L q n (j+k)) := (summable_nat_add_iff 1).mp hs
  refine ⟨hw, ?_, ?_⟩
  · exact h.tsum_eq.symm.trans_le
      (h.summable.tsum_le_tsum (fun k => (iter_step hL hq (j+k)).2) hw)
  · rw [hw.tsum_eq_zero_add, Nat.add_zero]
    exact add_le_add_right ((hs.tsum_le_tsum (fun k => (iter_step hL hq (j+k)).1)
      h.summable).trans_eq h.tsum_eq) _

private theorem iter_head_term (hL : tower n < L) (q : ℝ) (j : ℕ) :
    iterWait L q n j ≤ (log^[n] (L+j)) ^ (1-q) := by
  have hx := hL.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) j))
  have hx' := (one_le_tower n).trans hx.le
  have hf := iterFactor_pos (one_pos.trans_le hx') q n
  rw [iterWait, div_le_iff₀ (mul_pos (one_pos.trans_le hx') hf), mul_left_comm]
  exact one_le_mul_of_one_le_of_one_le hx' (factor_cancellation hx q)

theorem iterWait_tail (hL : tower n < L) (hq : 1 < q) :
    Summable (iterWait L q n) ∧
    ∃ c > 0, ∃ C > 0, ∀ j : ℕ,
      c * (logFloor^[n] (L+j))^(1-q) ≤ ∑' k : ℕ, iterWait L q n (j+k) ∧
      (∑' k : ℕ, iterWait L q n (j+k)) ≤ C * (logFloor^[n] (L+j))^(1-q) := by
  have hp := sub_pos.mpr hq
  refine ⟨by simpa only [zero_add] using (iter_shifted_tail hL hq 0).1,
    1 / (q-1), by positivity, 1 + 1 / (q-1), by positivity, fun j => ?_⟩
  obtain ⟨_, hm, hM⟩ := iter_shifted_tail hL hq j
  have hx := hL.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) j))
  rw [iter_floor_eq hx, add_mul, one_mul]
  exact ⟨hm, hM.trans (add_le_add_left (iter_head_term hL q j) _)⟩

#print axioms iterWait_tail

end Kirchhoff.Sharp
