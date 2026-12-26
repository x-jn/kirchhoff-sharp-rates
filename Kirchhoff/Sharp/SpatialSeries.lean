module

public import Kirchhoff.PDE.Sobolev
public import Kirchhoff.PDE.Topology
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section

/-!
# Derivatives of a rapidly convergent sine series

The mixed derivative theorem for the Dirichlet reconstruction applies
to a constant family with all positive time derivatives identically
zero. This yields the exact phase formula and a uniform derivative
bound on the entire real line.
-/

noncomputable section
namespace Kirchhoff.Sharp.Spatial

open Real MeasureTheory Set
open scoped ContDiff

variable {f : ℝ → ℝ} {a : ℕ → ℝ}

/-- Completeness, then continuity up to the endpoints, identifies the
given representative with the sum even at the endpoints. -/
theorem eqOn_sineSeries (hf : ContinuousOn f (Icc 0 π)) (ha : Summable (coeff f)) :
    EqOn f (sineSeries (coeff f)) (Icc 0 π) := by
  let g := sineSeries (coeff f)
  have hg : ContinuousOn g (Icc 0 π) := (continuous_sineSeries ha).continuousOn
  have hzero : f - g =ᵐ[stringMeasure] 0 := by
    apply coeff_complete (Dirichlet.memLp_of_continuousOn (hf.sub hg))
    intro n
    have hi := (Dirichlet.memLp_of_continuousOn hf).integrable_mul (memLp_sine n)
    have hj := (Dirichlet.memLp_of_continuousOn hg).integrable_mul (memLp_sine n)
    have he : coeff (f-g) n = coeff f n - coeff g n := by
      unfold coeff
      simp only [Pi.sub_apply, sub_mul]
      exact integral_sub hi hj
    rw [he, show coeff g n = coeff f n from coeff_sineSeries ha n, sub_self]
  have hae : f =ᵐ[volume.restrict (Icc 0 π)] g := by
    rw [Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := volume)).symm]
    exact hzero.mono fun _ h => sub_eq_zero.mp h
  apply Measure.eqOn_of_ae_eq hae hf hg
  rw [interior_Icc, closure_Ioo pi_pos.ne]

theorem rapid_of_moments (ha : ∀ k : ℕ, Summable (fun n => freq n^k * |a n|)) :
    RapidOn 1 (fun _ => a) :=
  fun _ _ k => ⟨_,ha k,fun _ _ _ => le_rfl⟩

theorem derivative_series (ha : RapidOn 1 (fun _ => a)) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (sineSeries a) x =
      ∑' n, a n * (√(2/π) * freq n^k) * sin (freq n*x + k*(π/2)) := by
  let X : ℕ → ℝ → ℕ → ℝ := fun j _ n => if j = 0 then freq n * a n else 0
  have hr : ∀ j, RapidOn 1 (X j) := by
    intro j
    rcases j with _|j
    · exact ha.mul_freq
    · intro τ hτ m
      refine ⟨fun _ => 0, summable_zero, fun _ _ n => ?_⟩
      simp [X]
  have hd : ∀ j, ∀ t ∈ Ico 0 (1:ℝ), ∀ n,
      HasDerivWithinAt (fun r => X j r n) (X (j+1) t n) (Ici 0) t := by
    intro j t _ n
    simpa only [X, Nat.succ_ne_zero, ite_false] using
      (hasDerivWithinAt_const t (Ici 0) (X j t n))
  have he : reconstruct (X 0) 0 = sineSeries a := by
    change sineSeries (fun n => X 0 0 n / freq n) = sineSeries a
    apply congrArg sineSeries
    exact funext fun n => mul_div_cancel_left₀ (a n) (freq_ne_zero n)
  have h := Joint.mixed_derivative hr hd 0 k (t := 0) ⟨le_rfl,zero_lt_one⟩ x
  rw [iteratedDerivWithin_zero, he] at h
  refine h.trans (tsum_congr fun n => ?_)
  simp only [Joint.term, X, ite_true, mul_div_cancel_left₀ _ (freq_ne_zero n)]

theorem even_boundary (ha : RapidOn 1 (fun _ => a)) (j : ℕ) :
    iteratedDeriv (2*j) (sineSeries a) 0 = 0 ∧
    iteratedDeriv (2*j) (sineSeries a) π = 0 := by
  have hp : ((2*j:ℕ):ℝ) * (π/2) = j * π := by push_cast; ring
  rw [derivative_series ha, derivative_series ha, hp]
  constructor
  · simp only [mul_zero, zero_add, sin_nat_mul_pi, tsum_zero]
  · simp only [sin_add, sin_freq_mul_pi, sin_nat_mul_pi, zero_mul, mul_zero, add_zero, tsum_zero]

theorem derivative_le (ha : RapidOn 1 (fun _ => a)) (k : ℕ)
    (hk : Summable (fun n => freq n^k * |a n|)) (x : ℝ) :
    |iteratedDeriv k (sineSeries a) x| ≤ √(2/π) * ∑' n, freq n^k * |a n| := by
  let v := fun n => a n * (√(2/π) * freq n^k) * sin (freq n*x + k*(π/2))
  have hm (n : ℕ) : ‖v n‖ ≤ √(2/π) * (freq n^k * |a n|) := by
    have hn := freq_pos n
    unfold v
    rw [Real.norm_eq_abs, abs_mul]
    apply (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans_eq
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ √(2/π) * freq n^k)]
    ring
  have hv : Summable v := (hk.mul_left _).of_norm_bounded hm
  rw [derivative_series ha, ← Real.norm_eq_abs, ← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hv.norm).trans (hv.norm.tsum_le_tsum hm (hk.mul_left _))

#print axioms eqOn_sineSeries
#print axioms derivative_series
#print axioms even_boundary
#print axioms derivative_le

end Kirchhoff.Sharp.Spatial
