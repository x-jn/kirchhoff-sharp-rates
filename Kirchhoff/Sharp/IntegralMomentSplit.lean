module

public import Kirchhoff.Sharp.NecessaryClock
public import Kirchhoff.Sharp.Asymptotic
public import Kirchhoff.PDE.Power

@[expose] public section

/-!
# Fractional moments at a moving spectral cutoff

A real cutoff separates the low modes controlled by the conserved
energy. Above it the exponential tail of the data bounds some modes.
The rest contribute at most a multiple of a fractional moment, where
the multiple is allowed to depend on the accumulated second moment.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {X : Flow} {T r t γ b α : ℝ} {φ : ℝ → ℝ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

/-- Every fixed smooth time admits a summable moment of every real
order. The majorizing constant here depends on the time. -/
theorem ModalData.moment (hw : ModalData X (weight γ b) r) (hv : X.Valid T)
    (hγ : 0 < γ) (hr : 0 < r) (ht : t ∈ Ico 0 T) (α : ℝ) :
    Summable (fun n => freq n ^ α * X.e n t) := by
  let Q := |X.b 0| + X.F t
  have hQ : 0 ≤ Q := add_nonneg (abs_nonneg _) (hv.F_nonneg ht)
  have hC := zero_lt_one.trans_le hv.C_ge
  have hf : Tendsto freq atTop atTop :=
    tendsto_atTop_mono (fun n => show (n:ℝ) ≤ freq n from
      le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  unfold ModalData at hw
  refine Summable.of_norm_bounded_eventually (hw.mul_left (X.C * exp Q)) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hf.eventually (weight_dominate hγ b (α/(2*r)))] with n hn
  have hp := freq_pos n
  have hz : freq n ^ α ≤ exp (2*r*weight γ b (freq n)) := by
    rw [← Real.exp_log (Real.rpow_pos_of_pos hp α), Real.log_rpow hp, Real.exp_le_exp]
    rw [div_mul_eq_mul_div] at hn
    exact (div_le_iff₀' (by positivity : 0 < 2*r)).mp hn
  have he : X.e n t ≤ X.C * X.e n 0 * exp Q :=
    (hv.coarse_bound n ht).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (div_le_self hQ (le_add_of_nonneg_left (Nat.cast_nonneg _))))
      (mul_nonneg hC.le (X.e_nonneg ..)))
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_pos_of_pos hp α).le (X.e_nonneg ..))]
  exact (mul_le_mul hz he (X.e_nonneg ..) (Real.exp_pos _).le).trans_eq (by ring)

/-- Identify the fractional series with actual squared power norms.
Both domains are checked, so no default value of an infinite sum enters. -/
theorem physical_moment (hu : SmoothSolution u T u₀ u₁) (ht : t ∈ Ico 0 T) (σ : ℝ)
    (hs : Summable (fun n => freq n ^ (4*σ) * (Flow.physical T u).e n t)) :
    InDomain (1/2+σ) (u t) ∧ InDomain σ (velocity u t) ∧
      HasSum (fun n => freq n ^ (4*σ) * (Flow.physical T u).e n t)
        (normSq (1/2+σ) (u t) + normSq σ (velocity u t)) := by
  obtain ⟨hf,hg⟩ := hu.energy_domains t ht
  have he (n : ℕ) : freq n ^ (4*σ) * (Flow.physical T u).e n t =
      freq n ^ (4*σ) * ((freq n * coeff (u t) n)^2 + coeff (velocity u t) n ^ 2) := by
    change freq n ^ (4*σ) * (coeff (velocity u t) n ^ 2 + freq n ^ 2 * coeff (u t) n ^ 2) = _
    rw [mul_pow, add_comm]
  have hs' := hs.congr he
  obtain ⟨h₁,h₂⟩ := (weightedEnergy_inDomain_iff hf.1 hg.1).mpr hs'
  refine ⟨h₁, h₂, ?_⟩
  rw [weightedEnergy_eq h₁ h₂]
  exact hs'.hasSum.congr_fun he

/-- The additive remainder depends on the data and radius, independently
of the cutoff, time and fractional order. -/
theorem moment_split (hv : X.Valid T) (hw : TailData X φ r) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (t N α D Z : ℝ), t ∈ Ico 0 T → 0 ≤ D →
      HasSum (fun n => freq n ^ α * X.e n t) Z →
      (∀ x : ℝ, N ≤ x → 0 < x → r * x * φ x ≤ |X.b 0| + X.F t → x^2 ≤ D * x^α) →
      X.M2 t ≤ X.E * N^2 + D * Z + A := by
  unfold TailData at hw
  let W := fun n => freq n ^ 2 * exp (r * φ (freq n)) * X.e n 0
  have hw₀ (n : ℕ) : 0 ≤ W n := mul_nonneg (by positivity) (X.e_nonneg ..)
  have hC : 0 < X.C := zero_lt_one.trans_le hv.C_ge
  refine ⟨X.C * ∑' n, W n, mul_nonneg hC.le (tsum_nonneg hw₀), ?_⟩
  intro t N α D Z ht hD hs hcut
  have hu := (((hv.energy t ht).mul_right (N^2)).add (hs.mul_left D)).add
    (hw.hasSum.mul_left X.C)
  have he := mul_le_mul_of_nonneg_right
    (sub_le_self X.E (by positivity : 0 ≤ (X.c t - 1)^2 / 2)) (sq_nonneg N)
  apply le_trans _ (add_le_add_left (add_le_add_left he _) _)
  rw [← hu.tsum_eq, ← (hv.mass t ht).tsum_eq]
  refine (hv.mass t ht).summable.tsum_le_tsum (fun n => ?_) hu.summable
  change freq n ^ 2 * X.e n t ≤ X.e n t * N^2 + D * (freq n ^ α * X.e n t) + X.C * W n
  have hx := freq_pos n
  have h0 := X.e_nonneg n t
  have h1 := mul_nonneg h0 (sq_nonneg N)
  have h2 := mul_nonneg hD (mul_nonneg (Real.rpow_pos_of_pos hx α).le h0)
  have h3 := mul_nonneg hC.le (hw₀ n)
  rcases le_total (freq n) N with hn|hn
  · apply le_trans _ (le_add_of_nonneg_right h3)
    apply le_trans _ (le_add_of_nonneg_right h2)
    rw [mul_comm _ (X.e n t)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hn 2) h0
  rcases le_total (r * freq n * φ (freq n)) (|X.b 0| + X.F t) with hq|hq
  · apply le_trans _ (le_add_of_nonneg_right h3)
    apply le_trans _ (le_add_of_nonneg_left h1)
    rw [← mul_assoc D]
    exact mul_le_mul_of_nonneg_right (hcut _ hn hx hq) h0
  · apply le_trans _ (le_add_of_nonneg_left (add_nonneg h1 h2))
    have he' : (|X.b 0| + X.F t) / freq n ≤ r * φ (freq n) := by
      rwa [div_le_iff₀ hx, mul_right_comm]
    apply (mul_le_mul_of_nonneg_left ((hv.coarse_bound n ht).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he')
        (mul_nonneg hC.le (X.e_nonneg ..)))) (sq_nonneg (freq n))).trans_eq
    unfold W
    ring

#print axioms ModalData.moment
#print axioms physical_moment
#print axioms moment_split

end Kirchhoff.Sharp
