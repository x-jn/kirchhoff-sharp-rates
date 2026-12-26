module

public import Kirchhoff.Numerals
public import Kirchhoff.Sharp.Window
public import Kirchhoff.Sharp.Data
public import Kirchhoff.Analysis.Duration

@[expose] public section

/-!
# A physical clock on the whole half-open interval

The entries of d are measured after the change of time unit. At an
interior seam the incoming generation takes over. The tail estimate
below holds on the closed interval of either adjacent generation.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Filter Set Real Duration Gevrey
open scoped Topology

def tail (w : ℕ → ℝ) (j : ℕ) := ∑' k : ℕ, w (j+k)

section
attribute [local instance] Kirchhoff.numeralTwo

def Z (σ : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :=
  normSq (1/2 + σ) (u t) + normSq σ (velocity u t)

end

/-- One partition of the entire physical lifespan for every moment. -/
structure Bands (a : ℝ) (w : ℕ → ℝ) (T : ℝ) (u : ℝ → ℝ → ℝ)
    (d : ℕ → ℝ) (i : ℝ → ℕ) : Prop where
  positive : ∀ j, 0 < d j
  total : HasSum d T
  lengths : ∃ c > 0, ∃ C > 0, ∀ j, c * w j ≤ d j ∧ d j ≤ C * w j
  covers : ∀ t ∈ Ico 0 T, t ∈ Ico (start d (i t)) (start d (i t + 1))
  limit : Tendsto i (𝓝[<] T) atTop
  clock : ∃ c > 0, ∃ C > 0, ∀ j t, t ∈ Icc (start d j) (start d (j+1)) →
    c * tail w j ≤ T-t ∧ T-t ≤ C * tail w j
  moments : ∀ σ : ℝ, 0 < σ → ∃ c > 0, ∃ C > 0, ∀ t ∈ Ico 0 T,
    c * (a ^ i t) ^ (4 * σ) ≤ Z σ u t ∧ Z σ u t ≤ C * (a ^ i t) ^ (4 * σ)

variable {L : Shift} {a T c C t : ℝ} {j : ℕ} {d : ℕ → ℝ}

theorem sum_from (hs : Summable d) (j : ℕ) : Summable (fun k => d (j+k)) := by
  simpa only [Nat.add_comm j] using (summable_nat_add_iff j).mpr hs

theorem tail_bounds (ha : 1 < a) (hL : L.Square a) (hs : HasSum d T)
    (hc : 0 < c) (_hC : 0 < C) (hd : ∀ j, c * L.w j ≤ d j ∧ d j ≤ C * L.w j)
    (ht : t ∈ Icc (start d j) (start d (j+1))) :
    c * L.d * tail L.w j ≤ T-t ∧ T-t ≤ C * tail L.w j := by
  have ha₀ := zero_lt_one.trans ha
  have hpos : 0 < L.d := pos_of_mul_pos_right (zero_lt_one.trans hL.growth) ha₀.le
  have h (n : ℕ) : start d n + tail d n = T := by
    rw [← hs.tsum_eq]
    simpa only [start, tail, Nat.add_comm n] using hs.summable.sum_add_tsum_nat_add n
  constructor
  · have hh : c * L.d * tail L.w j ≤ tail d (j+1) := by
      rw [tail, tail, ← tsum_mul_left]
      refine ((sum_from L.sums j).mul_left _).tsum_le_tsum (fun k => ?_)
        (sum_from hs.summable (j+1))
      rw [show j+1+k = j+k+1 by omega, mul_right_comm c, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (L.step (j+k)) hc.le).trans (hd _).1
    linarith only [hh, ht.2, h (j+1)]
  · have hh : tail d j ≤ C * tail L.w j := by
      rw [tail, tail, ← tsum_mul_left]
      exact (sum_from hs.summable j).tsum_le_tsum (fun k => (hd _).2)
        ((sum_from L.sums j).mul_left C)
    linarith only [hh, ht.1, h j]

end Kirchhoff.Sharp
