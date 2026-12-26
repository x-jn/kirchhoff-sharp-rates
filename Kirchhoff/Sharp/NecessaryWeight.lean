module

public import Kirchhoff.Sharp.AsymptoticSmooth

@[expose] public section

/-!
# Arbitrary spectral weights at a real cutoff

The coefficient identities and modal estimates are those of the Gevrey
predecessor. We extend the split to arbitrary weights. Smooth boundary
compatibility supplies the fourth spectral moment, so the half-radius
estimate here does not assume that the weight dominates a logarithm.

The cutoff proof adapts Jianuo Xu's NecessaryLogSplit (CC BY 4.0).
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {X : Flow} {T t r d : ℝ} {φ : ℝ → ℝ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

/-- Initial exponential summability in modal coordinates. -/
def ModalData (X : Flow) (φ : ℝ → ℝ) (r : ℝ) : Prop :=
  Summable (fun n => exp (2*r*φ (freq n)) * X.e n 0)

/-- The weighted upper tail needed after splitting at a real frequency. -/
def TailData (X : Flow) (φ : ℝ → ℝ) (d : ℝ) : Prop :=
  Summable (fun n => freq n ^ 2 * exp (d * φ (freq n)) * X.e n 0)

/-- The physical equation, differentiated boundary conditions and smoothness
give the fourth moment required for weighted interpolation. -/
theorem fourth_moment (hu : SmoothSolution u T u₀ u₁) (ht : t ∈ Ico 0 T) :
    Summable (fun n => freq n ^ 4 * (Flow.physical T u).e n t) := by
  simpa only [Real.rpow_natCast] using smooth_moment hu ht ((4:ℕ):ℝ)

/-- Cauchy's inequality works without monotonicity or growth of the weight. -/
theorem ModalData.half (hw : ModalData X φ r)
    (h₄ : Summable (fun n => freq n ^ 4 * X.e n 0)) : TailData X φ r := by
  unfold ModalData at hw
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (X.e_nonneg ..))
    (fun n => ?_) (h₄.add hw)
  change freq n ^ 2 * exp (r * φ (freq n)) * X.e n 0 ≤
    freq n ^ 4 * X.e n 0 + exp (2*r*φ (freq n)) * X.e n 0
  rw [← add_mul, mul_assoc 2, two_mul, exp_add]
  apply mul_le_mul_of_nonneg_right _ (X.e_nonneg n 0)
  nlinarith only [sq_nonneg (freq n ^ 2 - exp (r * φ (freq n))),
    sq_nonneg (freq n ^ 2), sq_nonneg (exp (r * φ (freq n)))]

/-- Real cutoff, with a uniform additive remainder independent of time,
spectral threshold and modal growth factor. Only the high-mode comparison
is needed, so a monotone minorant of the weight also suffices. -/
theorem real_split (h : X.Valid T) (hw : TailData X φ d) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (Q t N : ℝ), t ∈ Ico 0 T →
      (∀ n, N ≤ freq n → Q ≤ d * freq n * φ (freq n)) →
      (∀ n, X.e n t ≤ X.C * X.e n 0 * exp (Q / freq n)) →
      X.M2 t ≤ X.E * N ^ 2 + A := by
  unfold TailData at hw
  let W (n : ℕ) := freq n ^ 2 * exp (d * φ (freq n)) * X.e n 0
  have hw₀ (n : ℕ) : 0 ≤ W n := mul_nonneg (by positivity) (X.e_nonneg ..)
  have hC : 0 < X.C := zero_lt_one.trans_le h.C_ge
  refine ⟨X.C * ∑' n, W n, mul_nonneg hC.le (tsum_nonneg hw₀), ?_⟩
  intro Q t N ht hQ hm
  have hu := ((h.energy t ht).mul_right (N^2)).add (hw.hasSum.mul_left X.C)
  apply le_trans _ (add_le_add_left (mul_le_mul_of_nonneg_right
    (sub_le_self X.E (by positivity : 0 ≤ (X.c t - 1)^2 / 2)) (sq_nonneg N)) _)
  rw [← hu.tsum_eq, ← (h.mass t ht).tsum_eq]
  refine (h.mass t ht).summable.tsum_le_tsum (fun n => ?_) hu.summable
  change freq n ^ 2 * X.e n t ≤ X.e n t * N^2 + X.C * W n
  have hx := freq_pos n
  rcases le_total (freq n) N with hl|hl
  · apply le_trans _ (le_add_of_nonneg_right (mul_nonneg hC.le (hw₀ n)))
    rw [mul_comm _ (X.e n t)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hl 2) (X.e_nonneg ..)
  · have he : Q / freq n ≤ d * φ (freq n) := by
      rw [div_le_iff₀ hx, mul_right_comm]
      exact hQ n hl
    apply le_trans _ (le_add_of_nonneg_left (mul_nonneg (X.e_nonneg n t) (sq_nonneg N)))
    calc
      _ ≤ freq n ^ 2 * (X.C * X.e n 0 * exp (d * φ (freq n))) := by
          apply mul_le_mul_of_nonneg_left ((hm n).trans ?_) (sq_nonneg _)
          exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr he)
            (mul_nonneg hC.le (X.e_nonneg ..))
      _ = X.C * W n := by unfold W; ring

/-- Nonintegrability of the squared mass is necessary without any
additional regularity assumption on the spectrum. -/
theorem cumulative_diverges (h : X.Valid T) (hu : X.Unbounded T) :
    Tendsto X.F (𝓝[<] T) atTop := by
  apply tendsto_atTop.mpr
  intro x
  let C := X.C * exp (|X.b 0| + x)
  obtain ⟨t, ht, hlarge⟩ := hu √(C * X.M2 0)
  have hx : x ≤ X.F t := by
    by_contra! hsmall
    apply hlarge.not_ge
    apply Real.sqrt_le_sqrt
    have h₀ := (h.mass 0 h.zero).mul_left C
    rw [← (h.mass t ht).tsum_eq, ← h₀.tsum_eq]
    refine (h.mass t ht).summable.tsum_le_tsum (fun n => ?_) h₀.summable
    have hn : 1 ≤ freq n := le_add_of_nonneg_left (Nat.cast_nonneg n)
    have hq : (|X.b 0| + X.F t) / freq n ≤ |X.b 0| + x :=
      (div_le_self (add_nonneg (abs_nonneg _) (h.F_nonneg ht)) hn).trans
        (add_le_add_right hsmall.le _)
    have he := (h.coarse_bound n ht).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr hq) (mul_nonneg (zero_le_one.trans h.C_ge) (X.e_nonneg ..)))
    apply (mul_le_mul_of_nonneg_left he (sq_nonneg (freq n))).trans_eq
    unfold C
    ring
  filter_upwards [Ico_mem_nhdsLT h.positive, Ico_mem_nhdsLT ht.2] with s hs hs'
  exact hx.trans (h.F_mono ht hs hs'.1)

#print axioms cumulative_diverges
#print axioms fourth_moment
#print axioms ModalData.half
#print axioms real_split

end Kirchhoff.Sharp
