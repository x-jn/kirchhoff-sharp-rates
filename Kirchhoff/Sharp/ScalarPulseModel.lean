module

public import Kirchhoff.Sharp.FarBlock

@[expose] public section

/-!
# A scalar model with bounded variation in each generation

An arc parametrized on the unit interval with rate ρ describes the
oscillator x' = v, v' = -c x on an interval of length ρ. The stiffness
is constant on each such piece. At a join x and v are continuous.

In a complete generation of length D the integral of c is exactly D.
We allow partial first and last generations of length at most D, with
no mean constraint on these pieces. The stiffness can jump freely
between generations. No Kirchhoff self-consistency is imposed here.
-/

noncomputable section
namespace Kirchhoff.Sharp.ScalarPulse

open Gevrey.Averaging Real Finset

abbrev State := ℝ × ℝ

def sqSize (x : State) := sizeSq x.1 x.2

theorem sqSize_nonneg (x : State) : 0 ≤ sqSize x := sizeSq_nonneg ..

/-- The variation bound concerns the coefficient values on the
successive pieces within a single generation. -/
structure Pieces (U : ℕ → Arc) (m : ℕ) (x y : State) : Prop where
  chain : Chain 4 U m
  unit : ∀ i ≤ m, (U i).T = 1
  fixed : ∀ i ≤ m, ∀ t ∈ Set.Icc 0 (U i).T, (U i).c t = (U i).mean
  jumps : variation (fun i => (U i).mean) m ≤ 8
  start : ((U 0).x 0, (U 0).v 0) = x
  stop : ((U m).x (U m).T, (U m).v (U m).T) = y

def Full (D : ℝ) (x y : State) : Prop :=
  ∃ (U : ℕ → Arc) (m : ℕ), Pieces U m x y ∧
    blockTime U (m+1) = D ∧ blockOffset U 1 (m+1) = 0

def Part (D : ℝ) (x y : State) : Prop :=
  ∃ (U : ℕ → Arc) (m : ℕ), Pieces U m x y ∧ blockTime U (m+1) ≤ D

/-- A run of n generations. The two ends may cut through any piece. -/
def Run (D : ℕ → ℝ) (z : ℕ → State) (n : ℕ) : Prop :=
  ∀ i < n, Full (D i) (z i) (z (i+1)) ∨
    ((i = 0 ∨ i+1 = n) ∧ Part (D i) (z i) (z (i+1)))

variable {U : ℕ → Arc} {m n : ℕ} {x y : State} {D : ℝ}

private theorem conserved {u : Arc} (hv : Arc.Valid 4 u)
    (hc : ∀ t ∈ Set.Icc 0 u.T, u.c t = u.mean) :
    Distortion 0 (u.E u.mean 0) (u.E u.mean u.T) := by
  have hd (t : ℝ) (ht : t ∈ Set.Icc 0 u.T) : HasDerivAt (u.E u.mean) 0 t := by
    apply ((((hv.dx t ht).fun_pow 2).const_mul u.mean).fun_add
      ((hv.dv t ht).fun_pow 2)).congr_deriv
    rw [hc t ht]
    ring
  simpa only [zero_mul] using Distortion.of_deriv (r := 0) (Z := fun _ => 0)
    hv.time hd (by simp)

theorem Pieces.bounded (h : Pieces U m x y) : Distortion 40 (sqSize x) (sqSize y) := by
  let b := fun i => (U i).mean
  have hb (i : ℕ) (hi : i ≤ m) : Admissible 4 (b i) := (h.chain.valid i hi).mean_bounds
  have ht : Distortion (4 * variation b m)
      ((U 0).E (b 0) 0) ((U m).E (b m) (U m).T) := by
    have ha (i : ℕ) (hi : i ≤ m) :
        Distortion 0 ((U i).E (b i) 0) ((U i).E (b i) (U i).T) :=
      conserved (h.chain.valid i hi) (h.fixed i hi)
    have hj (i : ℕ) (hi : i < m) :
        Distortion (4 * |b (i+1) - b i|)
          ((U i).E (b i) (U i).T) ((U (i+1)).E (b (i+1)) 0) := by
      unfold Arc.E
      rw [(h.chain.join i hi).1,(h.chain.join i hi).2]
      exact (hb i hi.le).jump (hb (i+1) hi) h.chain.one _ _
    have hs := Distortion.chain (u := fun _ => 0) ha hj
    rw [sum_const_zero,zero_add,← Finset.mul_sum] at hs
    exact hs
  have h₁ := (hb 0 (Nat.zero_le _)).size_energy h.chain.one ((U 0).x 0) ((U 0).v 0)
  have h₂ := (hb m le_rfl).size_energy h.chain.one ((U m).x (U m).T) ((U m).v (U m).T)
  rw [← h.start,← h.stop]
  apply ((h₁.trans ht).trans h₂.symm).mono (sizeSq_nonneg ..) (sizeSq_nonneg ..)
  have hj : variation b m ≤ 8 := h.jumps
  linarith only [hj]

/-- At small scaled duration, exact cancellation gives a quadratic cost. -/
theorem Full.quadratic (h : Full D x y) :
    Distortion (40 * 4^5 * D^2) (sqSize x) (sqSize y) := by
  obtain ⟨U,m,hu,ht,hc⟩ := h
  have h₀ := hu.chain.block (show Admissible 4 1 by norm_num [Admissible])
  rw [blockCost,ht,hc,abs_zero,mul_zero,add_zero] at h₀
  rw [← hu.start,← hu.stop]
  simpa only [Arc.E,energy,one_mul,sqSize,sizeSq] using h₀

/-- The generation length for a given phase. -/
def length (q : ℝ) := 2 * π * q

def factor : ℝ := 40 + 40 * 4^5 * (2*π)^2

theorem factor_pos : 0 < factor := by unfold factor; positivity

theorem Full.capped {q : ℝ} (h : Full (length q) x y) :
    Distortion (factor * min 1 (q^2)) (sqSize x) (sqSize y) := by
  rcases le_total 1 (q^2) with hq | hq
  · obtain ⟨_,_,hu,_,_⟩ := h
    apply hu.bounded.mono (sqSize_nonneg x) (sqSize_nonneg y)
    rw [min_eq_left hq,mul_one]
    exact le_add_of_nonneg_right (by positivity)
  · apply h.quadratic.mono (sqSize_nonneg x) (sqSize_nonneg y)
    rw [min_eq_right hq,length,mul_pow,← mul_assoc,factor]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) (sq_nonneg _)

private theorem sum_cost {z : ℕ → State} {r : ℕ → ℝ}
    (h : ∀ i < n, Distortion (r i) (sqSize (z i)) (sqSize (z (i+1)))) :
    Distortion (∑ i ∈ range n, r i) (sqSize (z 0)) (sqSize (z n)) := by
  induction n with
  | zero => simpa using Distortion.refl (sqSize (z 0))
  | succ n ih =>
    rw [sum_range_succ]
    exact (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))).trans (h n (Nat.lt_succ_self _))

/-- The fixed cost covers both endpoints, even when the two lie in
one generation. -/
theorem Run.bound {q : ℕ → ℝ} {z : ℕ → State}
    (h : Run (fun i => length (q i)) z n) :
    Distortion (factor * (∑ i ∈ range n, min 1 ((q i)^2)) + 80) (sqSize (z 0)) (sqSize (z n)) := by
  let e : Finset ℕ := {0,n-1}
  have hc : e.card ≤ 2 := (card_insert_le ..).trans (by simp)
  have he : (∑ i ∈ range n, if i ∈ e then (40:ℝ) else 0) ≤ 80 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hs : (range n).filter (· ∈ e) ⊆ e := fun _ hj => (mem_filter.mp hj).2
    have h₁ : (((range n).filter (· ∈ e)).card:ℝ) ≤ 2 := by
      exact_mod_cast (card_le_card hs).trans hc
    linarith only [h₁]
  let r := fun i => factor * min 1 ((q i)^2) + if i ∈ e then 40 else 0
  have hh (i : ℕ) (hi : i < n) : Distortion (r i) (sqSize (z i)) (sqSize (z (i+1))) := by
    rcases h i hi with h₁ | ⟨h₁,_,_,hu,_⟩
    · apply h₁.capped.mono (sqSize_nonneg _) (sqSize_nonneg _)
      exact le_add_of_nonneg_right (by split <;> norm_num)
    · have hmem : i ∈ e := by simp only [e,mem_insert,mem_singleton]; omega
      apply hu.bounded.mono (sqSize_nonneg _) (sqSize_nonneg _)
      rw [show r i = factor * min 1 ((q i)^2) + 40 by simp [r,hmem]]
      exact le_add_of_nonneg_left (mul_nonneg factor_pos.le (le_min zero_le_one (sq_nonneg _)))
  apply (sum_cost hh).mono (sqSize_nonneg _) (sqSize_nonneg _)
  unfold r
  rw [sum_add_distrib,← Finset.mul_sum]
  exact add_le_add le_rfl he

end Kirchhoff.Sharp.ScalarPulse

#print axioms Kirchhoff.Sharp.ScalarPulse.Pieces.bounded
#print axioms Kirchhoff.Sharp.ScalarPulse.Full.quadratic
#print axioms Kirchhoff.Sharp.ScalarPulse.Run.bound
