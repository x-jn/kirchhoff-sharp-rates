module

public import Kirchhoff.Sharp.InverseIterated

@[expose] public section

/-!
# A second logarithm at the geometric packet frequency

The index may jump. For a tail comparable with a negative power of
log(L+j), the frequency a^j needs two logarithms. The statement here
keeps the full filter rather than sampling at the start of a generation.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Filter Set
open scoped Topology

variable {α : Type*} {l : Filter α} {j : α → ℕ} {h z : α → ℝ} {a p q : ℝ}

theorem shifted_scale_log (ha : 1 < a) (hj : Tendsto j l atTop) (L : ℝ) :
    Comparable l (fun t => L + (j t : ℝ)) (fun t => log (a ^ j t)) := by
  have hL := log_pos ha
  have hI : Tendsto (fun t => (j t : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hj
  have hX : Tendsto (fun t => a ^ j t) l atTop := (tendsto_pow_atTop_atTop_of_one_lt ha).comp hj
  apply Comparable.of_tendsto_div (one_div_pos.mpr hL)
    ((hX.eventually (eventually_gt_atTop 1)).mono fun _ ht => log_pos ht)
  have hr := ((hI.const_div_atTop L).add_const 1).div_const (log a)
  rw [zero_add] at hr
  apply hr.congr'
  filter_upwards [hI.eventually (eventually_gt_atTop 0)] with t ht
  rw [Real.log_pow]
  field_simp

theorem double_clock_of_shift (ha : 1 < a) (hj : Tendsto j l atTop) {L : ℝ}
    (hc : Comparable l h (fun t => log (L + (j t : ℝ)) ^ (1-q))) :
    Comparable l h (fun t => log (log (a ^ j t)) ^ (1-q)) := by
  have hX : Tendsto (fun t => a ^ j t) l atTop := (tendsto_pow_atTop_atTop_of_one_lt ha).comp hj
  have hx : Tendsto (fun t => log (a ^ j t)) l atTop := Real.tendsto_log_atTop.comp hX
  have hp := (hx.eventually (eventually_gt_atTop 1)).mono fun _ ht => log_pos ht
  exact hc.trans (((shifted_scale_log ha hj L).take_log hx).rpow hp (1-q))

theorem double_clock_of_tail (ha : 1 < a) (hj : Tendsto j l atTop) {w : ℕ → ℝ} {L : ℝ}
    (htail : ∃ c > 0, ∃ C > 0, ∀ n : ℕ,
      c * log (L+n)^(1-q) ≤ ∑' k : ℕ, w (n+k) ∧
      (∑' k : ℕ, w (n+k)) ≤ C * log (L+n)^(1-q))
    (hc : Comparable l h (fun t => ∑' k : ℕ, w (j t+k))) :
    Comparable l h (fun t => log (log (a ^ j t)) ^ (1-q)) := by
  obtain ⟨c, hc₀, C, hC, htail⟩ := htail
  apply double_clock_of_shift ha hj (L := L)
  exact hc.trans ⟨c, hc₀, C, hC, Eventually.of_forall fun t => htail (j t)⟩

theorem double_moment_of_tail (ha : 1 < a) (hj : Tendsto j l atTop) (hq : 1 < q)
    (hp : 0 < p) {w : ℕ → ℝ} {L : ℝ}
    (htail : ∃ c > 0, ∃ C > 0, ∀ n : ℕ,
      c * log (L+n)^(1-q) ≤ ∑' k : ℕ, w (n+k) ∧
      (∑' k : ℕ, w (n+k)) ≤ C * log (L+n)^(1-q))
    (hc : Comparable l h (fun t => ∑' k : ℕ, w (j t+k)))
    (hz : Comparable l z (fun t => (a ^ j t) ^ p)) :
    Comparable l (fun t => log (log (z t))) (fun t => h t ^ (-1 / (q-1))) :=
  double_clock_moment hq ((tendsto_pow_atTop_atTop_of_one_lt ha).comp hj) hp
    (double_clock_of_tail ha hj htail hc) hz

#print axioms double_clock_of_tail
#print axioms double_moment_of_tail

end Kirchhoff.Sharp
