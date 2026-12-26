module

public import Kirchhoff.Sharp.ScheduleSquare
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Counting squared phase costs

An arbitrary finite subset of the generations below the cutoff contributes
at most the cutoff. Above it a reciprocal square majorant telescopes.
-/

noncomputable section
namespace Kirchhoff.Sharp.Schedule

open Finset

variable {L Y : ℝ}

private theorem square_step {x : ℝ} (hx : 1 ≤ x) (Y : ℝ) :
    (Y/x)^2 ≤ 2*Y^2/x - 2*Y^2/(x+1) := by
  have hx₀ := zero_lt_one.trans_le hx
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg Y)]

private theorem square_tail (hL : 1 ≤ L) (hY : 1 ≤ Y)
    (s : Finset ℕ) (hs : ∀ j ∈ s, ⌈Y⌉₊ ≤ j) :
    (∑ j ∈ s, (Y/(L+j))^2) ≤ 2*Y := by
  let F := fun j : ℕ => 2*Y^2 / (L+j)
  let n := ⌈Y⌉₊
  let M := n + s.sup id + 1
  have hL₀ := zero_lt_one.trans_le hL
  have hY₀ := zero_lt_one.trans_le hY
  have hsub : s ⊆ Finset.Ico n M := by
    intro j hj
    have hj' : j ≤ s.sup id := Finset.le_sup (f := id) hj
    exact Finset.mem_Ico.mpr ⟨hs j hj, by unfold M; omega⟩
  have hM : n ≤ M := by unfold M; omega
  have hbound : F n ≤ 2*Y := by
    have hn : Y ≤ L+n := (Nat.le_ceil _).trans (le_add_of_nonneg_left hL₀.le)
    apply (div_le_iff₀ (hY₀.trans_le hn)).mpr
    linarith only [mul_le_mul_of_nonneg_left hn hY₀.le]
  calc
    _ ≤ ∑ j ∈ Finset.Ico n M, (Y/(L+j))^2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
    _ ≤ ∑ j ∈ Finset.Ico n M, (F j - F (j+1)) := by
      refine sum_le_sum fun j _ => ?_
      have hx := hL.trans (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) j))
      simpa only [F, Nat.cast_add, Nat.cast_one, add_assoc] using square_step hx Y
    _ = F n - F M := by
      rw [Finset.sum_Ico_eq_sub _ hM, Finset.sum_range_sub' F, Finset.sum_range_sub' F]
      ring
    _ ≤ _ := (sub_le_self _ (by unfold F; positivity)).trans hbound

/-- The estimate is uniform in the truncation and in the choice of a
subinterval. The supplied majorant is only needed past the cutoff. -/
theorem square_cut (hL : 1 ≤ L) (hY : 1 ≤ Y) (f : ℕ → ℝ)
    (hf : ∀ j, 0 ≤ f j)
    (h : ∀ j : ℕ, ⌈Y⌉₊ ≤ j → f j ≤ Y / (L+j)) (s : Finset ℕ) :
    (∑ j ∈ s, min 1 ((f j)^2)) ≤ 4*Y := by
  let n := ⌈Y⌉₊
  have h₁ : (∑ j ∈ s.filter (· < n), min 1 ((f j)^2)) ≤ 2*Y := by
    have hn : (n:ℝ) < Y+1 := Nat.ceil_lt_add_one (zero_le_one.trans hY)
    have hsub : s.filter (· < n) ⊆ range n :=
      fun _ hj => mem_range.mpr (mem_filter.mp hj).2
    calc
      _ ≤ ∑ _j ∈ s.filter (· < n), (1:ℝ) := sum_le_sum fun _ _ => min_le_left _ _
      _ = ((s.filter (· < n)).card : ℝ) := by simp
      _ ≤ (n:ℝ) := Nat.cast_le.mpr ((card_le_card hsub).trans_eq (card_range n))
      _ ≤ _ := by linarith only [hn, hY]
  have h₂ : (∑ j ∈ s.filter (fun j => ¬j < n), min 1 ((f j)^2)) ≤ 2*Y := by
    apply le_trans _ (square_tail hL hY (s.filter (fun j => ¬j < n))
      (fun j hj => le_of_not_gt (mem_filter.mp hj).2))
    exact sum_le_sum fun j hj => (min_le_right _ _).trans
      (pow_le_pow_left₀ (hf j) (h j (le_of_not_gt (mem_filter.mp hj).2)) 2)
  rw [← sum_filter_add_sum_filter_not s (· < n)]
  linarith only [h₁, h₂]

end Kirchhoff.Sharp.Schedule

