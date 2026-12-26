module

public import Kirchhoff.Sharp.InverseDouble
public import Kirchhoff.Sharp.InverseIterTail

@[expose] public section

/-!
# Reading an iterated logarithmic clock on a geometric grid

The truncation at the first logarithmic levels affects only a finite
part of the scalar clock. The conclusion uses ordinary logarithms.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Filter
open scoped Topology

variable {α : Type*} {l : Filter α} {j : α → ℕ} {h z : α → ℝ} {a p q : ℝ} {n : ℕ}

/-- Each logarithm of the index corresponds to one more logarithm
of the frequency. -/
theorem shifted_iter_scale (ha : 1 < a) (hj : Tendsto j l atTop) (L : ℝ) (n : ℕ) :
    Comparable l (fun t => log^[n] (L + (j t : ℝ))) (fun t => log^[n+1] (a ^ j t)) := by
  have hX : Tendsto (fun t => a ^ j t) l atTop := (tendsto_pow_atTop_atTop_of_one_lt ha).comp hj
  induction n with
  | zero => exact shifted_scale_log ha hj L
  | succ n ih =>
    simpa only [Function.iterate_succ_apply'] using
      ih.take_log (iterated_log_tendsto hX (n+1))

theorem iter_clock_of_shift (ha : 1 < a) (hj : Tendsto j l atTop) {L : ℝ}
    (hc : Comparable l h (fun t => (logFloor^[n] (L + (j t : ℝ))) ^ (1-q))) :
    Comparable l h (fun t => (log^[n+1] (a ^ j t)) ^ (1-q)) := by
  have hX : Tendsto (fun t => a ^ j t) l atTop := (tendsto_pow_atTop_atTop_of_one_lt ha).comp hj
  have hp := (iterated_log_tendsto hX (n+1)).eventually (eventually_gt_atTop 0)
  have hL : Tendsto (fun t => L + (j t : ℝ)) l atTop :=
    tendsto_atTop_add_const_left _ L (tendsto_natCast_atTop_atTop.comp hj)
  have hh : Comparable l h (fun t => (log^[n] (L + (j t : ℝ))) ^ (1-q)) := by
    refine hc.congr EventuallyEq.rfl ?_
    filter_upwards [hL.eventually (eventually_gt_atTop (tower n))] with t ht
    rw [iter_floor_eq ht]
  exact hh.trans ((shifted_iter_scale ha hj L n).rpow hp (1-q))

theorem iter_clock_of_tail (ha : 1 < a) (hj : Tendsto j l atTop) {w : ℕ → ℝ} {L : ℝ}
    (htail : ∃ c > 0, ∃ C > 0, ∀ m : ℕ,
      c * (logFloor^[n] (L+m))^(1-q) ≤ ∑' k : ℕ, w (m+k) ∧
      (∑' k : ℕ, w (m+k)) ≤ C * (logFloor^[n] (L+m))^(1-q))
    (hc : Comparable l h (fun t => ∑' k : ℕ, w (j t+k))) :
    Comparable l h (fun t => (log^[n+1] (a ^ j t)) ^ (1-q)) := by
  obtain ⟨c, hc₀, C, hC, htail⟩ := htail
  apply iter_clock_of_shift ha hj (L := L)
  exact hc.trans ⟨c, hc₀, C, hC, Eventually.of_forall fun t => htail (j t)⟩

theorem iter_moment_of_tail (ha : 1 < a) (hj : Tendsto j l atTop) (hq : 1 < q)
    (hp : 0 < p) {w : ℕ → ℝ} {L : ℝ}
    (htail : ∃ c > 0, ∃ C > 0, ∀ m : ℕ,
      c * (logFloor^[n] (L+m))^(1-q) ≤ ∑' k : ℕ, w (m+k) ∧
      (∑' k : ℕ, w (m+k)) ≤ C * (logFloor^[n] (L+m))^(1-q))
    (hc : Comparable l h (fun t => ∑' k : ℕ, w (j t+k)))
    (hz : Comparable l z (fun t => (a ^ j t) ^ p)) :
    Comparable l (fun t => log^[n+1] (z t)) (fun t => h t ^ (-1 / (q-1))) :=
  iterated_clock_moment n hq ((tendsto_pow_atTop_atTop_of_one_lt ha).comp hj) hp
    (iter_clock_of_tail ha hj htail hc) hz

#print axioms iter_clock_of_tail
#print axioms iter_moment_of_tail

end Kirchhoff.Sharp
