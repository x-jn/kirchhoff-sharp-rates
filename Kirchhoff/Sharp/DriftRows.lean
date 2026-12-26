module

public import Kirchhoff.Cascade.Trial

@[expose] public section

/-!
# Drift across finitely many generations of a trial table

A generation contains four edges, each with a possibly different number of
rows. At a common endpoint two rows are stored. An observable may change
there when the set of passive labels changes. We keep this cost separate
from the cost of advancing one physical step.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Drift

open Cascade Trial

variable {N : ℕ} {w : ℕ → ℕ} {d W : ℕ → ℝ} {F : Node N w → ℝ}

/-- Each edge costs at most the weight of its generation. The jump of an
observable between copies of an endpoint is allowed to cost two steps. -/
structure Rows (F : Node N w → ℝ) (d W : ℕ → ℝ) : Prop where
  nonneg : ∀ g, 0 ≤ d g
  decreasing : Antitone W
  budget : ∀ m, (Trial.length w m : ℝ) * d (m / 4) ≤ W (m / 4)
  step : ∀ s t, Step s t → |F s - F t| ≤ d (gen s)
  seam : ∀ s t, Join s t → |F s - F t| ≤ 2 * d (gen s)

namespace Rows

variable (h : Rows F d W)

include h

theorem step_budget (s : Node N w) : d (gen s) ≤ W (gen s) := by
  have hl : (1 : ℝ) ≤ Trial.length w (edge s) := by
    exact_mod_cast (Trial.length_pos w (edge s))
  exact (le_mul_of_one_le_left (h.nonneg _) hl).trans (h.budget (edge s))

theorem weight_nonneg (s : Node N w) : 0 ≤ W (gen s) :=
  (h.nonneg _).trans (h.step_budget s)

theorem from_start {m : ℕ} (hm : m < 4*N) (n : ℕ) (hn : n ≤ Trial.length w m) :
    |F (node hm (Nat.zero_le (Trial.length w m))) - F (node hm hn)| ≤
      (n : ℝ) * d (m / 4) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn' := (Nat.le_succ n).trans hn
    apply (abs_sub_le _ (F (node hm hn')) _).trans
    have hs : Step (node hm hn') (node hm hn) := ⟨rfl, rfl⟩
    apply (add_le_add (ih hn') (h.step _ _ hs)).trans_eq
    change (n : ℝ) * d (m / 4) + d (m / 4) = _
    rw [Nat.cast_succ, add_mul, one_mul]

theorem from_start_le (s : Node N w) :
    |F (node (edge_lt s) (Nat.zero_le (Trial.length w (edge s)))) - F s| ≤
      W (gen s) := by
  have H := h.from_start (edge_lt s) (index s) (index_le s)
  rw [node_ext (s := node (edge_lt s) (index_le s)) (t := s) rfl rfl] at H
  exact H.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (index_le s))
    (h.nonneg _)).trans (h.budget _))

theorem same {s t : Node N w} (he : edge s = edge t) :
    |F s - F t| ≤ 2 * W (gen s) := by
  have hs := h.from_start_le s
  have ht := h.from_start_le t
  have hv : node (edge_lt t) (Nat.zero_le (Trial.length w (edge t))) =
      node (edge_lt s) (Nat.zero_le (Trial.length w (edge s))) :=
    node_ext he.symm rfl
  rw [hv, show gen t = gen s by rw [gen, gen, he]] at ht
  rw [abs_sub_comm] at hs
  rw [two_mul]
  exact (abs_sub_le ..).trans (add_le_add hs ht)

theorem across {s t : Node N w} (k : ℕ) (he : edge t = edge s + k) :
    |F s - F t| ≤ (2 + 4 * (k : ℝ)) * W (gen s) := by
  induction k generalizing t with
  | zero =>
    simpa only [Nat.cast_zero, mul_zero, add_zero] using h.same he.symm
  | succ k ih =>
    have hm : edge s + k < 4*N := by have := edge_lt t; omega
    let u : Node N w := node hm (le_refl (Trial.length w (edge s + k)))
    let v : Node N w := node (edge_lt t) (Nat.zero_le (Trial.length w (edge t)))
    have huv : Join u v := ⟨he, rfl, rfl⟩
    have hu : W (gen u) ≤ W (gen s) := h.decreasing
      (Nat.div_le_div_right (Nat.le_add_right (edge s) k))
    have hv : W (gen v) ≤ W (gen s) := h.decreasing
      (Nat.div_le_div_right (show edge s ≤ edge t by omega))
    have h₁ := ih (t := u) rfl
    have h₂ := (h.seam _ _ huv).trans
      (mul_le_mul_of_nonneg_left ((h.step_budget u).trans hu) (by norm_num))
    have h₃ := (h.same (s := v) (t := t) rfl).trans
      (mul_le_mul_of_nonneg_left hv (by norm_num))
    apply (abs_sub_le _ (F u) _).trans
    apply (add_le_add h₁ ((abs_sub_le _ (F v) _).trans (add_le_add h₂ h₃))).trans_eq
    rw [Nat.cast_succ]
    ring

end Rows

/-- One block of width `P` can span at most `4*P+3` edge changes. -/
def blockCost (P : ℕ) : ℝ := 2 + 4 * ((4 * P + 3 : ℕ) : ℝ)

theorem blockCost_pos (P : ℕ) : 0 < blockCost P := by
  unfold blockCost
  positivity

theorem Rows.block (h : Rows F d W) (P : ℕ) {s t : Node N w}
    (hst : gen s ≤ gen t) (hP : gen t ≤ gen s + P) :
    |F s - F t| ≤ blockCost P * W (gen s) := by
  have aux (u v : Node N w) (he : edge u ≤ edge v) (hg : gen v ≤ gen u + P) :
      |F u - F v| ≤ blockCost P * W (gen u) := by
    have hk : edge v - edge u ≤ 4 * P + 3 := by unfold gen at hg; omega
    apply (h.across (edge v - edge u) (Nat.add_sub_of_le he).symm).trans
    unfold blockCost
    exact mul_le_mul_of_nonneg_right
      (by gcongr) (h.weight_nonneg u)
  rcases le_total (edge s) (edge t) with he | he
  · exact aux s t he hP
  · have hg : gen t = gen s := le_antisymm (Nat.div_le_div_right he) hst
    rw [abs_sub_comm, ← hg]
    exact aux t s he (by omega)

end Kirchhoff.Gevrey.Drift
