module

public import Kirchhoff.Sharp.IntegralCompensation
public import Kirchhoff.Sharp.IntegralPeak

@[expose] public section

/-!
# Matching upper order for power-logarithmic data

A mass upper bound at the comparison scale alone controls the compensated
moment from above at order 1 / (h log(1/h)). No tail estimate is needed
in this direction.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {X : Flow} {T γ b C x : ℝ}

private theorem cost_product (γ b : ℝ) (hx : 0 < x) :
    weight (1-γ) (-1-b) x * (x * weight γ b x * log (exp 1+x)) = x^2 := by
  have hl := log_shift_pos hx
  rw [weight, weight, Real.rpow_sub hx, Real.rpow_sub hl, Real.rpow_neg_one, Real.rpow_one]
  field_simp

private theorem compensated_floor (hγ : 0 < γ) (hγ' : γ < 1) (b : ℝ) :
    ∃ c > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n : ℕ,
      c*h*log (1/h)*compensation (weight γ b) (freq n) ≤ 1 + freq n^2 / rate γ b h^2 := by
  obtain ⟨c,hc,hs⟩ := weight_moment_floor hγ hγ' one_pos
    (α := 2) (b := b) (Or.inl (by linarith only [hγ]))
  obtain ⟨a,ha,hmono⟩ := weight_mono (sub_pos.mpr hγ') (-1-b)
  have hlarge : ∀ᶠ x : ℝ in atTop, a^2 ≤ weight (1-γ) (-1-b) x := by
    filter_upwards [weight_dominate (sub_pos.mpr hγ') (-1-b) (a^2),
      eventually_ge_atTop (exp 1)] with x hw hx
    exact (le_mul_of_one_le_right (sq_nonneg a)
      ((le_log_iff_exp_le ((exp_pos 1).trans_le hx)).mpr hx)).trans hw
  have ht := rate_tendsto hγ' b
  refine ⟨c, hc, ?_⟩
  filter_upwards [hs, Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1),
    ht.eventually hlarge, ht.eventually (eventually_gt_atTop 0)] with h hs' hh hw hf n
  have hh' := hh.1
  have hl := log_pos ((one_lt_div hh').mpr hh.2)
  simp only [one_mul, Real.rpow_two] at hs'
  have hbound (y : ℝ) (hy : 0 < y) (hfy : rate γ b h ≤ y) :
      c*h*log (1/h)*weight (1-γ) (-1-b) y ≤ y^2 / rate γ b h^2 := by
    rw [le_div_iff₀ (by positivity)]
    have h₁ := mul_le_mul_of_nonneg_right (hs' y hfy) (weight_pos hy (1-γ) (-1-b)).le
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hy)
    linarith only [h₁, congrArg (fun v => v*y^2) (cost_product γ b hy)]
  have hx := freq_pos n
  have hy : freq n ≤ spectralCost (weight γ b) (freq n) :=
    le_mul_of_one_le_right hx.le (le_max_left _ _)
  have hy' := hx.trans_le hy
  have hu : compensation (weight γ b) (freq n) ≤ weight (1-γ) (-1-b) (freq n) := by
    rw [compensation, div_le_iff₀ (mul_pos hy' (log_shift_pos hy')), ← cost_product γ b hx]
    exact mul_le_mul_of_nonneg_left (mul_le_mul
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hx.le)
      (Real.log_le_log (by positivity) (add_le_add_right hy _))
      (log_shift_pos hx).le hy'.le) (weight_pos hx _ _).le
  rcases le_total (rate γ b h) (freq n) with hn|hn
  · exact ((mul_le_mul_of_nonneg_left hu (by positivity)).trans (hbound _ hx hn)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hw' : compensation (weight γ b) (freq n) ≤ weight (1-γ) (-1-b) (rate γ b h) := by
    rcases le_total a (freq n) with h|h
    · exact hu.trans (hmono h (h.trans hn) hn)
    have h₁ : 1 ≤ spectralCost (weight γ b) (freq n) :=
      (le_add_of_nonneg_left (Nat.cast_nonneg n)).trans hy
    have h₂ : 1 ≤ log (exp 1 + spectralCost (weight γ b) (freq n)) :=
      (le_log_iff_exp_le (by positivity)).mpr (le_add_of_nonneg_right hy'.le)
    exact (div_le_self (sq_nonneg _) (one_le_mul_of_one_le_of_one_le h₁ h₂)).trans
      ((pow_le_pow_left₀ hx.le h 2).trans hw)
  have hu' := hbound _ hf le_rfl
  rw [div_self (by positivity)] at hu'
  exact ((mul_le_mul_of_nonneg_left hw' (by positivity)).trans hu').trans
    (le_add_of_nonneg_right (by positivity))

/-- The compensated moment has bounded normalization on every flow with
the optimal mass upper order. -/
theorem compensated_upper (hv : X.Valid T) (hγ : 0 < γ) (hγ' : γ < 1)
    (hM : ∀ᶠ h in 𝓝[>] (0:ℝ), X.M (T-h) ≤ C * rate γ b h) :
    ∃ D : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ),
      h * log (1/h) * compensatedMoment X (weight γ b) (T-h) ≤ D := by
  obtain ⟨c, hc, hf⟩ := compensated_floor hγ hγ' b
  refine ⟨(X.E+C^2)/c,?_⟩
  filter_upwards [hf,hM,Ioo_mem_nhdsGT hv.positive,
    (rate_tendsto hγ' b).eventually (eventually_gt_atTop 0)] with h hn hm ht hr
  have ht' : T-h ∈ Ico 0 T := ⟨(sub_pos.mpr ht.2).le, sub_lt_self _ ht.1⟩
  have hu := pow_le_pow_left₀ (show 0 ≤ X.M (T-h) from sqrt_nonneg _) hm 2
  rw [hv.sq ht',mul_pow] at hu
  have hs := (compensatedMoment_hasSum hv (weight γ b) ht').mul_left (c*h*log (1/h))
  have hs' := (hv.energy _ ht').add ((hv.mass _ ht').div_const (rate γ b h^2))
  rw [le_div_iff₀' hc, ← mul_assoc, ← mul_assoc, ← hs.tsum_eq]
  apply le_trans _ (add_le_add (sub_le_self _ (by positivity :
    0 ≤ (X.c (T-h)-1)^2/2)) ((div_le_iff₀ (sq_pos_of_pos hr)).mpr hu))
  rw [← hs'.tsum_eq]
  refine hs.summable.tsum_le_tsum (fun n => ?_) hs'.summable
  simpa only [add_mul,one_mul,div_mul_eq_mul_div,mul_assoc] using
    (mul_le_mul_of_nonneg_right (hn n) (X.e_nonneg n (T-h)))

#print axioms compensated_upper

end Kirchhoff.Sharp
