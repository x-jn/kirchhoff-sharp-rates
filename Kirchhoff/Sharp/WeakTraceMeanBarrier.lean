module

public import Kirchhoff.Sharp.WeakTraceMean
public import Kirchhoff.Sharp.NecessaryProfile

@[expose] public section

/-!
# Simultaneous terminal estimates from an integrated coefficient

The same finite packet yields moment bounds, band localization and
a lower bound for the mass primitive. The hypothesis controls the
normalized integral of departure, allowing a different reference
stiffness for each final interval.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary Escape
open scoped Topology

variable {T a b c A γ r τ Ω ω : ℝ} {φ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
  {u₀ u₁ : ℝ → ℝ} {p q : ℕ → ℝ}

/-- A finite packet lies between the excluded low frequencies and an
upper cutoff prescribed by the current norm. -/
theorem TracePair.mean_lower_cutoff (h : TracePair T u p q) (hu : SmoothSolution u T u₀ u₁)
    (hT : 0 < T) (ha : 0 < a) (hc : 0 < c) (hm : a+c < escapedMass p q (doubledEnergy u 0))
    (hw : TerminalData φ r p q) (hΩ : MeanStiffnessRate T u Ω) (hω : Ω < ω) :
    let X := Flow.physical T u
    ∀ R : ℝ, ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ N : ℝ, 0 < N →
      (∀ n, R ≤ freq n → freq n ≤ N → ω*freq n*d ≤ 2*r*φ (freq n)) →
      (∃ F : Finset ℕ, (∀ n ∈ F, N < freq n ∧ freq n < M u (T-d)/√a) ∧
        c ≤ ∑ n ∈ F, X.e n (T-d)) ∧
      √c * N ≤ M u (T-d) ∧ ∀ σ : ℝ, 0 < σ → c * N^(4*σ) ≤ Z σ u (T-d) := by
  intro X R
  have hC : 0 ≤ X.C := zero_le_one.trans (valid hu hT).C_ge
  filter_upwards [h.amplified_packet hu hT ha hc hm hw R X.C,
    h.compare_at_mean hu hT hΩ hω,Ioo_mem_nhdsGT hT] with d hd hcmp hd' N hN hlow
  have ht : T-d ∈ Ico 0 T := ⟨(sub_pos.mpr hd'.2).le,sub_lt_self _ hd'.1⟩
  obtain ⟨F,hF,hcF⟩ := hd
  have hfreq (n : ℕ) (hn : n ∈ F) : N < freq n := by
    by_contra! hle
    obtain ⟨hn₁,_,hn₃⟩ := hF n hn
    exact hn₃.not_ge ((hcmp n).1.trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (hlow n hn₁ hle)) (mul_nonneg hC (by positivity))))
  have hsum : c ≤ ∑ n ∈ F, ((freq n * coeff (u (T-d)) n)^2 + coeff (velocity u (T-d)) n^2) := by
    simpa only [Flow.e,Flow.physical,mul_pow,add_comm] using hcF
  have H (σ : ℝ) (hσ : 0 < σ) : c * N^(4*σ) ≤ Z σ u (T-d) := by
    have hp := (smooth_domains hu ht (1/2+σ)).1
    have hq := (smooth_domains hu ht σ).2
    rw [Z,weightedEnergy_eq hp hq]
    exact Escape.moment_lower (by positivity) hN.le (fun n hn => (hfreq n hn).le) hsum
      (summable_weightedEnergy hp hq)
  refine ⟨⟨F,fun n hn => ⟨hfreq n hn,(hF n hn).2.1⟩,hcF⟩,?_,H⟩
  have hs := Real.sqrt_le_sqrt (H (1/2) (by norm_num))
  rw [show (4:ℝ)*(1/2) = 2 by norm_num, Real.rpow_two, Real.sqrt_mul hc.le,
    Real.sqrt_sq hN.le, sqrt_Z] at hs
  exact hs

theorem TracePair.mean_power_log (h : TracePair T u p q) (hu : SmoothSolution u T u₀ u₁)
    (hT : 0 < T) (ha : 0 < a) (hc : 0 < c) (hm : a+c < escapedMass p q (doubledEnergy u 0))
    (hγ : 0 < γ) (hγ' : γ < 1) (hr : 0 < r) (hw : TerminalData (weight γ b) r p q)
    (hΩ : MeanStiffnessRate T u Ω) (hA : 0 < A)
    (hs : Ω/(2*r) < A^(γ-1) * (1/(1-γ):ℝ)^b)
    (hτ : τ < c*A^2 / ((1+γ)/(1-γ))) :
    let X := Flow.physical T u
    ∀ᶠ d in 𝓝[>] (0:ℝ),
      (∃ F : Finset ℕ, (∀ n ∈ F, A*rate γ b d < freq n ∧ freq n < M u (T-d)/√a) ∧
        c ≤ ∑ n ∈ F, X.e n (T-d)) ∧
      √c * (A*rate γ b d) ≤ M u (T-d) ∧
      (∀ σ : ℝ, 0 < σ → c * (A*rate γ b d)^(4*σ) ≤ Z σ u (T-d)) ∧
      τ * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) d ≤ I T u d := by
  intro X
  have h₂ : 0 < 2*r := by positivity
  obtain ⟨ω,hω,hω'⟩ := exists_between ((div_lt_iff₀ h₂).mp hs)
  obtain ⟨R,_,hW⟩ := weight_quotient_decreasing hγ' b
  have hlim := (weight_ratio hγ hγ' b hA).eventually_const_lt ((div_lt_iff₀ h₂).mpr hω')
  have hlow : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ n, R ≤ freq n → freq n ≤ A*rate γ b d →
      ω*freq n*d ≤ 2*r*weight γ b (freq n) := by
    filter_upwards [hlim,self_mem_nhdsWithin] with d hv hd n hn hx
    have hd₀ : 0 < d := hd
    have hbound := ((lt_div_iff₀ hd₀).mp hv).le.trans (hW hn (hn.trans hx) hx)
    have hf := freq_pos n
    calc
      _ = 2*r * (ω/(2*r) * d) * freq n := by field_simp
      _ ≤ 2*r * (weight γ b (freq n) / freq n) * freq n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbound h₂.le) hf.le
      _ = _ := by field_simp
  have hpos := ((rate_tendsto hγ' b).const_mul_atTop hA).eventually (eventually_gt_atTop 0)
  have hh := ((h.mean_lower_cutoff hu hT ha hc hm hw hΩ hω R).and (hpos.and hlow)).mono
    (fun d hd => hd.1 _ hd.2.1 hd.2.2)
  have hM : ∀ᶠ d in 𝓝[>] (0:ℝ),
      √c*A * profileTime (((1+γ)/(1-γ)+1)/2) ((2*b/(1-γ))/2) d ≤ X.M (T-d) := by
    rw [rate_profile_eq hγ' b]
    filter_upwards [hh] with d hd
    rw [mul_assoc]
    exact hd.2.1
  have hτ' : τ < (√c*A)^2 / ((1+γ)/(1-γ)) := by
    rw [mul_pow,sq_sqrt hc.le]
    exact hτ
  have hp := sub_pos.mpr hγ'
  have hk : 0 < (1+γ)/(1-γ) := by positivity
  have hi := mass_integral_lower (valid hu hT) hk (by positivity : 0 ≤ √c*A) hM hτ'
  filter_upwards [hh,hi] with d hd hd'
  exact ⟨hd.1,hd.2.1,hd.2.2,hd'⟩

end Kirchhoff.Sharp

#print axioms Kirchhoff.Sharp.TracePair.mean_lower_cutoff
#print axioms Kirchhoff.Sharp.TracePair.mean_power_log
