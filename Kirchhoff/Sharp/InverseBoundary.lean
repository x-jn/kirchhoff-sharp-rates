module

public import Kirchhoff.Sharp.InverseDoubleTail

@[expose] public section

/-!
# The summability boundary of the doubly logarithmic waits

At exponent one a primitive is log log x. The resulting divergence of
the scalar clock concerns this schedule alone.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter
open scoped Topology

variable {L q : ℝ}

private theorem endpoint_step (hL : 1 < L) (j : ℕ) :
    log (log (L + (↑(j+1):ℝ))) - log (log (L+j)) ≤ doubleWait L 1 j := by
  have hx := hL.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) j))
  have hd : L + (↑(j+1) : ℝ) - (L+j) = 1 := by push_cast; ring
  have deriv (x : ℝ) (h : 1 < x) :
      HasDerivAt (fun y => log (log y)) (1 / (x * log x)) x := by
    have h₁ := one_pos.trans h
    have h₂ := log_pos h
    apply ((Real.hasDerivAt_log h₁.ne').log h₂.ne').congr_deriv
    field_simp
  obtain ⟨z, hz, h⟩ := exists_hasDerivAt_eq_slope (fun x => log (log x))
    (fun x => 1 / (x * log x)) (show L+j < L+(↑(j+1):ℝ) by linarith only [hd])
    (fun _ ht => (deriv _ (hx.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun _ ht => deriv _ (hx.trans ht.1))
  rw [hd, div_one] at h
  have hx' := one_pos.trans hx
  have hl := log_pos hx
  rw [← h, doubleWait, Real.rpow_one]
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul hz.1.le (log_le_log hx' hz.1.le) hl.le (hx'.trans hz.1).le)

private theorem endpoint_diverges (hL : 1 < L) : ¬ Summable (doubleWait L 1) := by
  intro hs
  have ht : Tendsto (fun j : ℕ => L + (j:ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ L tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun j : ℕ => log (log (L+j))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp ht)
  obtain ⟨n, hn⟩ := (hlog.eventually
    (eventually_gt_atTop ((∑' j, doubleWait L 1 j) + log (log L)))).exists
  have hsum := (Finset.sum_le_sum (s := Finset.range n) (fun i _ => endpoint_step hL i)).trans
    (hs.sum_le_tsum _ (fun i _ => (doubleWait_pos hL 1 i).le))
  rw [Finset.sum_range_sub (fun j : ℕ => log (log (L+j))), Nat.cast_zero, add_zero] at hsum
  exact hn.not_ge (sub_le_iff_le_add.mp hsum)

theorem doubleWait_summable_iff (hL : 1 < L) : Summable (doubleWait L q) ↔ 1 < q := by
  refine ⟨fun hs => ?_, fun hq => (doubleWait_tail hL hq).1⟩
  by_contra! hq
  apply endpoint_diverges hL
  have ht : Tendsto (fun j : ℕ => log (L+j)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ L tendsto_natCast_atTop_atTop)
  apply Summable.of_norm_bounded_eventually hs
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [ht.eventually (eventually_ge_atTop 1)] with j hj
  have hx := (one_pos.trans hL).trans_le (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) j))
  have hl := one_pos.trans_le hj
  rw [Real.norm_of_nonneg (doubleWait_pos hL 1 j).le]
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hj hq) hx.le)

#print axioms doubleWait_summable_iff

end Kirchhoff.Sharp
