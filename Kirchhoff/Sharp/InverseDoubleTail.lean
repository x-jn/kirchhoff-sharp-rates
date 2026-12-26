module

public import Kirchhoff.Sharp.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The doubly logarithmic clock

The mean value theorem bounds the difference of adjacent primitive values
between two successive waits. Telescoping then gives a two-sided estimate
on each infinite tail. The use of a moving intermediate point follows
Jianuo Xu's power-clock comparison in Gevrey/ShiftTail (CC BY 4.0).
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter
open scoped Topology

def doubleWait (L q : ℝ) (j : ℕ) := 1 / ((L + j) * log (L + j) ^ q)

variable {L q : ℝ}

theorem doubleWait_pos (hL : 1 < L) (q : ℝ) (j : ℕ) : 0 < doubleWait L q j := by
  have h := hL.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) j))
  have hh := one_pos.trans h
  have hl := log_pos h
  unfold doubleWait
  positivity

private def primitive (q x : ℝ) := 1 / (q-1) * log x ^ (1-q)

private theorem primitive_derivative (hq : 1 < q) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (primitive q) (-(1 / (x * log x ^ q))) x := by
  have hx' := one_pos.trans hx
  have h₁ := log_pos hx
  have h₂ := sub_pos.mpr hq
  apply (((Real.hasDerivAt_log hx'.ne').rpow_const (p := 1-q)
    (Or.inl h₁.ne')).const_mul (1/(q-1))).congr_deriv
  rw [show 1-q-1 = -q by ring, Real.rpow_neg h₁.le]
  field_simp
  ring

private theorem primitive_step (hL : 1 < L) (hq : 1 < q) (j : ℕ) :
    doubleWait L q (j+1) ≤ primitive q (L+j) - primitive q (L+↑(j+1)) ∧
    primitive q (L+j) - primitive q (L+↑(j+1)) ≤ doubleWait L q j := by
  have hx := hL.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) j))
  have hd : L + (↑(j+1) : ℝ) - (L+j) = 1 := by push_cast; ring
  obtain ⟨z, hz, h⟩ := exists_hasDerivAt_eq_slope (primitive q)
    (fun x => -(1 / (x * log x ^ q))) (show L+j < L+(↑(j+1):ℝ) by linarith only [hd])
    (fun _ ht => (primitive_derivative hq (hx.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun _ ht => primitive_derivative hq (hx.trans ht.1))
  rw [hd, div_one, ← neg_inj, neg_neg, neg_sub] at h
  rw [← h]
  have mono {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
      1 / (y * log y ^ q) ≤ 1 / (x * log x ^ q) := by
    have hx' := one_pos.trans hx
    have hl := log_pos hx
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul hxy (Real.rpow_le_rpow hl.le (log_le_log hx' hxy) (one_pos.trans hq).le)
        (by positivity) (hx'.le.trans hxy))
  exact ⟨mono (hx.trans hz.1) hz.2.le, mono hx hz.1.le⟩

private theorem primitive_differences (hL : 1 < L) (hq : 1 < q) (j : ℕ) :
    HasSum (fun k : ℕ =>
      primitive q (L + ↑(j+k)) - primitive q (L + ↑(j+(k+1)))) (primitive q (L+j)) := by
  have h₀ (k : ℕ) :
      0 ≤ primitive q (L + ↑(j+k)) - primitive q (L + ↑(j+(k+1))) :=
    (doubleWait_pos hL q (j+k+1)).le.trans (primitive_step hL hq (j+k)).1
  have ht : Tendsto (fun k : ℕ => L + (↑(j+k) : ℝ)) atTop atTop := by
    simp_rw [Nat.cast_add, ← add_assoc]
    exact tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have hp : Tendsto (fun k : ℕ => primitive q (L + ↑(j+k))) atTop (𝓝 0) := by
    simpa only [primitive, Function.comp_def, neg_sub, mul_zero] using
      ((tendsto_rpow_neg_atTop (sub_pos.mpr hq)).comp
        (Real.tendsto_log_atTop.comp ht)).const_mul (1/(q-1))
  apply (hasSum_iff_tendsto_nat_of_nonneg h₀ _).mpr
  simp_rw [Finset.sum_range_sub' (fun k : ℕ => primitive q (L + ↑(j+k))), Nat.add_zero]
  simpa only [sub_zero] using hp.const_sub (primitive q (L+j))

private theorem shifted_tail (hL : 1 < L) (hq : 1 < q) (j : ℕ) :
    Summable (fun k : ℕ => doubleWait L q (j+k)) ∧
    primitive q (L+j) ≤ ∑' k : ℕ, doubleWait L q (j+k) ∧
    (∑' k : ℕ, doubleWait L q (j+k)) ≤ doubleWait L q j + primitive q (L+j) := by
  have h := primitive_differences hL hq j
  have hs : Summable (fun k : ℕ => doubleWait L q (j+(k+1))) :=
    Summable.of_nonneg_of_le (fun _ => (doubleWait_pos hL q _).le)
      (fun k => (primitive_step hL hq (j+k)).1) h.summable
  have hw : Summable (fun k : ℕ => doubleWait L q (j+k)) := (summable_nat_add_iff 1).mp hs
  refine ⟨hw, ?_, ?_⟩
  · exact h.tsum_eq.symm.trans_le
      (h.summable.tsum_le_tsum (fun k => (primitive_step hL hq (j+k)).2) hw)
  · rw [hw.tsum_eq_zero_add, Nat.add_zero]
    exact add_le_add_right ((hs.tsum_le_tsum (fun k => (primitive_step hL hq (j+k)).1)
      h.summable).trans_eq h.tsum_eq) _

private theorem head_term (hL : 1 < L) (q : ℝ) (j : ℕ) :
    doubleWait L q j ≤ 1 / log L * log (L+j) ^ (1-q) := by
  have hl := log_pos hL
  have hx := hL.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) j))
  have hx' := one_pos.trans hx
  have h₁ := log_pos hx
  have hm := log_le_log (one_pos.trans hL)
    (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) j))
  have he := hm.trans (le_mul_of_one_le_left h₁.le hx.le)
  rw [doubleWait, Real.rpow_sub h₁, Real.rpow_one]
  field_simp
  exact he

/-- The tail remains comparable from the first generation. Both constants
are independent of the point in the sequence and of the cutoff. -/
theorem doubleWait_tail (hL : 1 < L) (hq : 1 < q) :
    Summable (doubleWait L q) ∧
    ∃ c > 0, ∃ C > 0, ∀ j : ℕ,
      c * log (L+j)^(1-q) ≤ ∑' k : ℕ, doubleWait L q (j+k) ∧
      (∑' k : ℕ, doubleWait L q (j+k)) ≤ C * log (L+j)^(1-q) := by
  have hl := log_pos hL
  have hp := sub_pos.mpr hq
  refine ⟨by simpa only [zero_add] using (shifted_tail hL hq 0).1,
    1 / (q-1), by positivity, 1 / log L + 1 / (q-1), by positivity, fun j => ?_⟩
  obtain ⟨_, hm, hM⟩ := shifted_tail hL hq j
  rw [add_mul]
  exact ⟨hm, hM.trans (add_le_add_left (head_term hL q j) _)⟩

#print axioms doubleWait_tail

end Kirchhoff.Sharp
