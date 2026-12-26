module

public import Kirchhoff.Sharp.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Order and comparison of power-logarithmic spectral weights

All powers below are real, including the power of the logarithm. Monotonicity
is needed only on a tail. The comparisons hold for any two radii and depend
on the lexicographic order of the parameter pairs.

The logarithmic increment bound and the shifted-power estimate adapt
Jianuo Xu's estimates in Gevrey/NecessaryLogSplit and NecessaryLogWeights.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter
open scoped Topology

variable {x y γ δ b d r : ℝ}

theorem log_shift_pos (hx : 0 < x) : 0 < log (exp 1 + x) :=
  log_pos ((one_lt_exp_iff.mpr zero_lt_one).trans (lt_add_of_pos_right _ hx))

theorem weight_pos (hx : 0 < x) (γ b : ℝ) : 0 < weight γ b x :=
  mul_pos (Real.rpow_pos_of_pos hx γ) (Real.rpow_pos_of_pos (log_shift_pos hx) b)

/-- A uniform increment inequality, including the case of a negative
logarithmic exponent. -/
theorem weight_le_of_log (hγ : 0 ≤ γ) (hx : 0 < x) (hxy : x ≤ y)
    (h : -b ≤ γ * log (exp 1 + x)) : weight γ b x ≤ weight γ b y := by
  have hy := hx.trans_le hxy
  have h₁ := log_shift_pos hx
  have h₂ := log_le_log (by positivity : 0 < exp 1 + x) (add_le_add_right hxy (exp 1))
  have h₃ := h₁.trans_le h₂
  have hs : log (exp 1 + y) - log (exp 1 + x) ≤ log y - log x := by
    rw [← log_div (by positivity) (by positivity), ← log_div hy.ne' hx.ne']
    apply log_le_log (by positivity)
    rw [div_le_div_iff₀ (by positivity) hx]
    linarith only [mul_le_mul_of_nonneg_left hxy (exp_pos 1).le]
  have hlog := log_le_sub_one_of_pos (div_pos h₃ h₁)
  rw [log_div h₃.ne' h₁.ne'] at hlog
  have hu : -b * (log (log (exp 1 + y)) - log (log (exp 1 + x))) ≤
      γ * (log y - log x) := by
    calc
      _ ≤ γ * log (exp 1 + x) * (log (log (exp 1 + y)) - log (log (exp 1 + x))) :=
        mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (log_le_log h₁ h₂))
      _ ≤ γ * log (exp 1 + x) * (log (exp 1 + y) / log (exp 1 + x) - 1) :=
        mul_le_mul_of_nonneg_left hlog (mul_nonneg hγ h₁.le)
      _ = γ * (log (exp 1 + y) - log (exp 1 + x)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hs hγ
  rw [← log_le_log_iff (weight_pos hx γ b) (weight_pos hy γ b)]
  unfold weight
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_rpow hx, log_rpow hy, log_rpow h₁, log_rpow h₃]
  linarith only [hu]

theorem weight_mono (hγ : 0 < γ) (b : ℝ) :
    ∃ x₀ > 0, MonotoneOn (weight γ b) (Ici x₀) := by
  refine ⟨exp (-b / γ), exp_pos _, ?_⟩
  intro x hx y _ hxy
  have hx' := (exp_pos _).trans_le (mem_Ici.mp hx)
  apply weight_le_of_log hγ.le hx' hxy
  apply (div_le_iff₀' hγ).mp
  exact (le_log_iff_exp_le (by positivity)).mpr
    ((mem_Ici.mp hx).trans (le_add_of_nonneg_left (exp_pos 1).le))

private theorem shifted_power_le (q : ℝ) {p : ℝ} (hp : 0 < p) (hr : 0 < r) :
    ∀ᶠ x : ℝ in atTop, log (exp 1 + x) ^ q ≤ r * x ^ p := by
  have ht : Tendsto (fun x : ℝ => exp 1 + x) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_id
  have hs := (isLittleO_log_rpow_rpow_atTop q hp).bound
    (show 0 < r / (2:ℝ)^p by positivity)
  filter_upwards [ht.eventually hs, eventually_ge_atTop (exp 1)] with x hsx he
  have hx := (exp_pos _).trans_le he
  have hy := log_shift_pos hx
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hsx
  apply hsx.trans
  calc
    _ ≤ r / 2^p * (2 * x)^p := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by linarith only [he]) hp.le) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by positivity) hx.le, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]

private theorem weight_le_of_factor {c : ℝ} (hx : 0 < x)
    (h : c * log (exp 1 + x)^(d-b) ≤ r * x^(γ-δ)) :
    c * weight δ d x ≤ r * weight γ b x := by
  have hy := log_shift_pos hx
  have hc := mul_le_mul_of_nonneg_right h
    (mul_nonneg (Real.rpow_pos_of_pos hx δ).le (Real.rpow_pos_of_pos hy b).le)
  rw [Real.rpow_sub hy, Real.rpow_sub hx] at hc
  unfold weight
  field_simp at hc
  linarith only [hc]

/-- Moving to a larger power, or increasing the logarithmic exponent
at the same power, absorbs any fixed change of radius. -/
theorem weight_lex (h : δ < γ ∨ δ = γ ∧ d < b) (c : ℝ) (hr : 0 < r) :
    ∀ᶠ x : ℝ in atTop, c * weight δ d x ≤ r * weight γ b x := by
  rcases h with h | ⟨rfl, h⟩
  · have hc := shifted_power_le (d-b) (sub_pos.mpr h)
      (show 0 < r / (|c| + 1) by positivity)
    filter_upwards [hc, eventually_gt_atTop 0] with x hcx hx
    have hl := log_shift_pos hx
    apply weight_le_of_factor hx
    apply (mul_le_mul_of_nonneg_right
      (show c ≤ |c| + 1 by linarith only [le_abs_self c])
      (Real.rpow_pos_of_pos hl (d-b)).le).trans
    rw [div_mul_eq_mul_div] at hcx
    exact (le_div_iff₀' (by positivity : 0 < |c| + 1)).mp hcx
  · have ht : Tendsto (fun x : ℝ => log (exp 1 + x)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ _ tendsto_id)
    have hu := ((tendsto_rpow_neg_atTop (sub_pos.mpr h)).comp ht).const_mul c
    rw [mul_zero] at hu
    filter_upwards [hu.eventually_le_const hr, eventually_gt_atTop 0] with x hx hx'
    apply weight_le_of_factor hx'
    simpa only [Function.comp_def, neg_sub, sub_self, Real.rpow_zero, mul_one] using hx

theorem weight_power_dominate (hγ : 0 < γ) (b C : ℝ) :
    ∀ᶠ x : ℝ in atTop, C * x^(γ/2) ≤ weight γ b x := by
  simpa only [weight, Real.rpow_zero, mul_one, one_mul] using
    (weight_lex (d := 0) (b := b) (Or.inl (half_lt_self hγ)) C zero_lt_one)

theorem weight_dominate (hγ : 0 < γ) (b C : ℝ) :
    ∀ᶠ x : ℝ in atTop, C * log x ≤ weight γ b x := by
  filter_upwards [weight_lex (d := 1) (b := b) (Or.inl hγ) |C| zero_lt_one,
    eventually_gt_atTop 1] with x hx hx'
  have hpos := zero_lt_one.trans hx'
  simp only [weight, Real.rpow_zero, Real.rpow_one, one_mul] at hx
  apply le_trans _ hx
  exact mul_le_mul (le_abs_self C)
    (log_le_log hpos (le_add_of_nonneg_left (exp_pos 1).le))
    (log_pos hx').le (abs_nonneg C)

end Kirchhoff.Sharp
