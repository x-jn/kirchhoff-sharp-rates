module

public import Kirchhoff.Sharp.NecessaryDerivativeModes

@[expose] public section

/-!
# Strong convergence of the terminal displacement quotients

Truncating each squared error at a fixed summable envelope gives a
dominated series. The remaining sum is bounded by a constant times
the total energy divided by the square of the cutoff multiplier.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary TerminalDifference
open scoped Topology

variable {T K : ℝ} {p q : ℕ → ℝ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

private theorem terminal_envelope (h : TracePair T u p q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (hK : 0 < K) :
    let X := Flow.physical T u
    let b := fun n => envelope X K * (p n^2+q n^2)
    let f := fun t n => min (error X T p q t n ^ 2) (b n)
    Tendsto (fun t => ∑' n, f t n) (𝓝[<] T) (𝓝 0) ∧
      ∀ t ∈ Ico 0 T, (∑' n, error X T p q t n ^ 2) ≤ (∑' n, f t n) + 3/K^2 * X.E := by
  intro X b f
  have hs : Summable b := (h.psum.add h.qsum).mul_left (envelope X K)
  have hb (n : ℕ) : 0 ≤ b n := by unfold b envelope; positivity
  have hf (t : ℝ) (n : ℕ) : 0 ≤ f t n := le_min (sq_nonneg _) (hb n)
  constructor
  · have hi (n : ℕ) : Tendsto (fun t => f t n) (𝓝[<] T) (𝓝 0) := by
      have hz := (fixed_error h hu hT n).pow 2
      rw [zero_pow (by decide : (2:ℕ) ≠ 0)] at hz
      exact squeeze_zero (fun t => hf t n) (fun _ => min_le_left _ _) hz
    rw [show (0:ℝ) = ∑' _ : ℕ, (0:ℝ) from tsum_zero.symm]
    refine tendsto_tsum_of_dominated_convergence (f := f) hs hi ?_
    apply Eventually.of_forall
    intro t n
    rw [Real.norm_eq_abs,abs_of_nonneg (hf t n)]
    exact min_le_right _ _
  · intro t ht
    have hft := Summable.of_nonneg_of_le (hf t) (fun _ => min_le_right _ _) hs
    have hh := hft.hasSum.add (((valid hu hT).energy t ht).mul_left (3/K^2))
    have hle (n : ℕ) : error X T p q t n ^ 2 ≤ f t n + 3/K^2 * X.e n t := by
      change error X T p q t n ^ 2 ≤ min _ (b n) + _
      rcases le_total (error X T p q t n ^ 2) (b n) with h₁|h₁
      · rw [min_eq_left h₁]
        exact le_add_of_nonneg_right (mul_nonneg (by positivity) (X.e_nonneg ..))
      · rw [min_eq_right h₁]
        exact error_bound h hu hT hK ht n
    have he := Summable.of_nonneg_of_le (fun n => sq_nonneg (error X T p q t n))
      hle hh.summable
    apply (he.tsum_le_tsum hle hh.summable).trans
    rw [hh.tsum_eq]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity))
      (by positivity))

theorem TracePair.modal_derivative_sq (h : TracePair T u p q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) :
    Tendsto (fun t => ∑' n, error (Flow.physical T u) T p q t n ^ 2)
      (𝓝[<] T) (𝓝 0) := by
  let X := Flow.physical T u
  have ht : Tendsto (fun K : ℝ => 3/K^2 * X.E) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,inv_pow,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_mul]
      using (((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).const_mul (3:ℝ)).mul_const X.E
  refine tendsto_order.mpr ⟨fun ε hε => ?_,fun ε hε => ?_⟩
  · exact Eventually.of_forall fun t => hε.trans_le (tsum_nonneg fun _ => sq_nonneg _)
  obtain ⟨K,hK,hK'⟩ :=
    ((eventually_gt_atTop 0).and (ht.eventually_lt_const (half_pos hε))).exists
  obtain ⟨hl,hb⟩ := terminal_envelope h hu hT hK
  filter_upwards [Ico_mem_nhdsLT hT,hl.eventually_lt_const (half_pos hε)] with t ht' hh
  exact (hb t ht').trans_lt ((add_lt_add hh hK').trans_eq (add_halves ε))

#print axioms TracePair.modal_derivative_sq

end Kirchhoff.Sharp
