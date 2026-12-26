module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Integrating a monotone spectral cost without differentiating it

Let G denote a monotone lower bound for frequency times the spectral
weight. A right-endpoint rectangle at each geometric scale contributes
the factor (a+1)/a⁴, which tends to two as the ratio decreases to one.
-/

noncomputable section
namespace Kirchhoff.Sharp.ClockIntegral

open Real Set Filter MeasureTheory
open scoped Topology

variable {G : ℝ → ℝ} {N x y a z C : ℝ}

def factor (a : ℝ) := (a+1) / a^4

theorem integrable (hN : 0 < N) (hm : MonotoneOn G (Ici N)) (hx : N ≤ x) (hy : x ≤ y) :
    IntervalIntegrable (fun v => G v / v^3) volume x y := by
  have hi : uIcc x y ⊆ Ici N := by
    rw [uIcc_of_le hy]
    exact fun _ hv => hx.trans hv.1
  have hcont : ContinuousOn (fun v => (v^3)⁻¹) (uIcc x y) :=
    (continuousOn_id.pow 3).inv₀ (fun v hv => pow_ne_zero 3 (hN.trans_le (hi hv)).ne')
  simpa only [div_eq_mul_inv] using
    ((hm.mono hi).intervalIntegrable (μ := volume)).mul_continuousOn hcont

theorem rectangle (hN : 0 < N) (hp : 0 ≤ G N) (hm : MonotoneOn G (Ici N))
    (hx : N ≤ x) (ha : 1 < a) :
    factor a * (∫ v in x..a*x, G v / v^3) ≤
      G (a*x)/(a*x)^2 - G (a*x)/(a*(a*x))^2 := by
  have hx' := hN.trans_le hx
  have ha' := zero_lt_one.trans ha
  have hy := le_mul_of_one_le_left hx'.le ha.le
  have hf : 0 ≤ factor a := by unfold factor; positivity
  have hpoint (v : ℝ) (hv : v ∈ Icc x (a*x)) : G v / v^3 ≤ G (a*x) / x^3 := by
    have hp' := hp.trans (hm le_rfl (hx.trans hv.1) (hx.trans hv.1))
    have hg := hm (hx.trans hv.1) (hx.trans hy) hv.2
    exact div_le_div₀ (hp'.trans hg) hg (by positivity) (pow_le_pow_left₀ hx'.le hv.1 3)
  have hi := intervalIntegral.integral_mono_on hy (integrable hN hm hx hy)
    (intervalIntegrable_const (c := G (a*x)/x^3)) hpoint
  apply (mul_le_mul_of_nonneg_left hi hf).trans_eq
  rw [intervalIntegral.integral_const, smul_eq_mul, factor]
  field_simp
  ring

/-- A dyadic bound first establishes actual integrability. Only then
do we take the limit along grids of arbitrary ratio. -/
theorem exhaust (hN : 0 < N) (hp : 0 ≤ G N) (hm : MonotoneOn G (Ici N))
    (hz : 0 < z)
    (hs : ∀ a > 1, ∀ m : ℕ, factor a * z * (∫ v in N..a^m*N, G v / v^3) ≤ C) :
    IntegrableOn (fun v => G v / v^3) (Ioi N) ∧
      2 * z * (∫ v in Ioi N, G v / v^3) ≤ C := by
  have hpow (a : ℝ) (ha : 1 < a) : Tendsto (fun m : ℕ => a^m*N) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt ha).atTop_mul_const hN
  have h₂ (m : ℕ) : N ≤ 2^m*N := le_mul_of_one_le_left hN.le
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  have hpos : 0 < factor 2 * z := by unfold factor; positivity
  have hi : IntegrableOn (fun v => G v / v^3) (Ioi N) := by
    apply integrableOn_Ioi_of_intervalIntegral_norm_bounded (C / (factor 2*z)) N
      (fun i => (integrable hN hm le_rfl (h₂ i)).1) (hpow 2 (by norm_num))
    apply Eventually.of_forall
    intro m
    have he : (∫ v in N..2^m*N, ‖G v / v^3‖) = ∫ v in N..2^m*N, G v / v^3 := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le (h₂ m)] at hv
      have hv' := hN.trans_le hv.1
      exact Real.norm_of_nonneg (div_nonneg (hp.trans (hm le_rfl hv.1 hv.1)) (by positivity))
    rw [he, le_div_iff₀' hpos]
    exact hs 2 (by norm_num) m
  refine ⟨hi,?_⟩
  have hh (a : ℝ) (ha : 1 < a) : factor a * z * (∫ v in Ioi N, G v / v^3) ≤ C :=
    le_of_tendsto ((intervalIntegral_tendsto_integral_Ioi N hi (hpow a ha)).const_mul
      (factor a*z)) (Eventually.of_forall (hs a ha))
  have ht : Tendsto (fun a : ℝ => a) (𝓝[>] (1:ℝ)) (𝓝 1) :=
    tendsto_id'.mpr nhdsWithin_le_nhds
  have hf : Tendsto factor (𝓝[>] (1:ℝ)) (𝓝 2) := by
    have hh' := (ht.add_const 1).div (ht.pow 4) (by norm_num)
    norm_num at hh'
    exact hh'
  apply le_of_tendsto ((hf.mul_const z).mul_const (∫ v in Ioi N, G v / v^3))
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact hh a ha

#print axioms rectangle
#print axioms exhaust

end Kirchhoff.Sharp.ClockIntegral
