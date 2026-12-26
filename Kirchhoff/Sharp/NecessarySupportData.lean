module

public import Kirchhoff.Sharp.NecessarySupport

@[expose] public section

/-!
# Admissibility of the logarithmic cost of a given spectrum

The proof splits at a logarithm of the frequency. On one side a single
polynomial moment suffices, and on the other the energy of the mode
itself supplies the required summable majorant.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {T x r e W : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

private theorem support_bound (hx : 1 ≤ x) (he : 0 ≤ e) (hr : 0 < r) (hr' : 2*r < 1)
    (hw : 0 < e → W ≤ max 1 (-log e)) :
    exp (2*r*W) * e ≤ 1 / x^2 + exp (2*r) * (x^(2*r*(2/(1-2*r))) * e) := by
  have hx' := zero_lt_one.trans_le hx
  have hd := sub_pos.mpr hr'
  rcases he.eq_or_lt with he|he
  · subst e
    simp only [mul_zero,add_zero]
    positivity
  rcases le_or_gt W (1 + 2/(1-2*r)*log x) with h|h
  · apply le_trans _ (le_add_of_nonneg_left (by positivity : 0 ≤ 1/x^2))
    rw [← mul_assoc, Real.rpow_def_of_pos hx', ← exp_add]
    apply mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) he.le
    linarith only [mul_le_mul_of_nonneg_left h hr.le]
  · have hl := log_nonneg hx
    have h₀ : 1 < W := lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) h
    have h₁ := (le_max_iff.mp (hw he)).resolve_left h₀.not_ge
    have h₂ : 2 * log x ≤ (1-2*r)*W := by
      rw [← div_le_iff₀' hd, ← div_mul_eq_mul_div]
      exact (le_add_of_nonneg_left zero_le_one).trans h.le
    apply le_trans _ (le_add_of_nonneg_right (by positivity))
    rw [← log_le_log_iff (by positivity) (by positivity), log_mul (exp_pos _).ne' he.ne',
      log_exp,log_div one_ne_zero (by positivity),log_one,log_pow]
    push_cast
    linarith only [h₁,h₂]

theorem support_data (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hr : 0 < r) (hr' : 2*r < 1) :
    Data (supportWeight (inputEnergy u₀ u₁)) r u₀ u₁ := by
  let a := inputEnergy u₀ u₁
  let s := 2*r*(2/(1-2*r))
  have hp : Summable (fun n => 1 / freq n ^ 2) := by
    simpa only [freq, Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  have hm : Summable (fun n => freq n ^ s * a n) := by
    simpa only [a,inputEnergy_modal hu] using smooth_moment hu ⟨le_rfl,hT⟩ s
  change Summable (fun n => exp (2*r*supportWeight a (freq n)) * a n)
  have ha (n : ℕ) : 0 ≤ a n := by unfold a inputEnergy; positivity
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (exp_pos _).le (ha n)) (fun n => ?_)
    (hp.add (hm.mul_left (exp (2*r))))
  apply support_bound (le_add_of_nonneg_left (Nat.cast_nonneg n)) (ha n) hr hr'
  intro hn
  rw [supportWeight,div_le_iff₀' (freq_pos n)]
  exact supportCost_le le_rfl hn

#print axioms support_data

end Kirchhoff.Sharp
