module

public import Kirchhoff.Sharp.SpatialBounds
public import Kirchhoff.PDE.Topology

@[expose] public section

/-!
# From spatial Gevrey bounds to sine coefficient decay

Green's identity can be iterated because every even derivative vanishes
at the two ends. The recursion only uses derivatives on the closed
interval, so the data need no imposed smooth extension to the line.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set MeasureTheory
open scoped ContDiff

variable {s : ℝ} {f : ℝ → ℝ}

theorem SpatialGevrey.smooth_deriv (hf : SpatialGevrey s f) (k : ℕ) :
    ContDiffOn ℝ ∞ (iteratedDerivWithin k f (Icc 0 π)) (Icc 0 π) := by
  induction k with
  | zero => rw [iteratedDerivWithin_zero]; exact hf.smooth
  | succ k ih =>
    rw [iteratedDerivWithin_succ]
    exact ih.derivWithin (uniqueDiffOn_Icc pi_pos) (by simp)

theorem SpatialGevrey.even_coeff (hf : SpatialGevrey s f) (n j : ℕ) :
    |coeff (iteratedDerivWithin (2*j) f (Icc 0 π)) n| = freq n^(2*j) * |coeff f n| := by
  induction j with
  | zero => simp
  | succ j ih =>
    let g := iteratedDerivWithin (2*j) f (Icc 0 π)
    have hd : ContDiffOn ℝ 2 g (Icc 0 π) := (hf.smooth_deriv _).of_le (by simp)
    have hl := coeff_laplacian hd (hf.boundary j).1 (hf.boundary j).2 n
    have he : coeff (iteratedDerivWithin (2*(j+1)) f (Icc 0 π)) n =
        -coeff (laplacian g) n := by
      rw [Nat.mul_succ, iteratedDerivWithin_succ, iteratedDerivWithin_succ,
        coeff, coeff, ← integral_neg]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro x hx
      simp only [laplacian_eq_neg_derivWithin hx, neg_mul, neg_neg, g]
    rw [he, abs_neg, hl, abs_mul, abs_of_nonneg (sq_nonneg _)]
    change freq n^2 * |coeff (iteratedDerivWithin (2*j) f (Icc 0 π)) n| = _
    rw [ih, Nat.mul_succ, pow_add]
    ring

theorem SpatialGevrey.coeff_bounds (hf : SpatialGevrey s f) {C A : ℝ} (hC : 0 < C)
    (hA : 0 < A) (hb : ∀ (k : ℕ) x, x ∈ Icc 0 π →
      |iteratedDerivWithin k f (Icc 0 π) x| ≤ C * A^k * (k.factorial:ℝ)^s) (n j : ℕ) :
    freq n^(2*j) * |coeff f n| ≤ C * √(2/π) * π * A^(2*j) * ((2*j).factorial:ℝ)^s := by
  rw [← hf.even_coeff n j, ← Real.norm_eq_abs, coeff]
  let B := C * A^(2*j) * ((2*j).factorial:ℝ)^s
  have hm : volume (Ioo (0:ℝ) π) < ⊤ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  apply (norm_setIntegral_le_of_norm_le_const (C := B * √(2/π)) hm ?_).trans_eq
  · rw [Real.volume_real_Ioo, sub_zero, max_eq_left pi_pos.le]
    unfold B
    ring
  · intro x hx
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hb _ _ (Ioo_subset_Icc_self hx)) (abs_sine_le _ _)
      (abs_nonneg _) (by unfold B; positivity)

theorem SpatialGevrey.decay (hf : SpatialGevrey s f) (hs : 0 < s) :
    ∃ r : ℝ, 0 < r ∧ Spatial.Decay s r f := by
  obtain ⟨C,A,hC,hA,hb⟩ := hf.bounds
  let D := C * √(2/π) * π
  have hD : 0 < D := by unfold D; positivity
  refine ⟨((A*exp 1)⁻¹)^(1/s:ℝ),by positivity,D * exp 2,by positivity,fun n => ?_⟩
  exact Spatial.optimize_even hs hA hD (freq_pos n) (abs_nonneg _) (hf.coeff_bounds hC hA hb n)

#print axioms SpatialGevrey.even_coeff
#print axioms SpatialGevrey.decay

end Kirchhoff.Sharp
