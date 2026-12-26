module

public import Kirchhoff.Sharp.InverseIterSharp
public import Kirchhoff.Sharp.ScheduleDoubleWeight
public import Kirchhoff.Sharp.Threshold

@[expose] public section

/-!
# Exact constants for the two shifted logarithms

The ratio between the two spectral weights tends to one. Thus every
strictly smaller radius at the floored weight can be used to estimate
the original solution. The strict constants retain the full radius.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {q r s c T : ℝ} {n : ℕ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

private theorem log_ratio_add (a : ℝ) :
    Tendsto (fun x => log (a+x) / log x) atTop (𝓝 1) := by
  have ht := ((show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id).const_div_atTop a).add_const 1
  rw [zero_add] at ht
  have ht' : Tendsto (fun x => (a+x) / x) atTop (𝓝 1) := by
    apply ht.congr'
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp only [add_div, div_self hx.ne']
  simpa only [Nat.zero_add, Function.iterate_one] using
    iterLog_ratio_succ (n := 0) (X := fun x => a+x) ht' one_pos

theorem iterWeight_double_ratio (q : ℝ) :
    Tendsto (fun x => iterWeight q 1 x / doubleWeight q x) atTop (𝓝 1) := by
  have ht : Tendsto (fun x => log (log (exp (exp 1)+x)) / log (log x)) atTop (𝓝 1) := by
    simpa only [Function.iterate_succ_apply, Function.iterate_zero_apply] using
      iterLog_ratio_succ (n := 1) (X := fun x => exp (exp 1)+x)
        (log_ratio_add (exp (exp 1))) one_pos
  have hv := (log_ratio_add (exp 1)).mul (ht.rpow_const (p := q) (Or.inl one_ne_zero))
  rw [Real.one_rpow, one_mul] at hv
  apply hv.congr'
  filter_upwards [eventually_gt_atTop (exp (exp 1))] with x hx
  have hx₀ := (exp_pos _).trans hx
  have hx₁ := (exp_lt_exp.mpr (one_lt_exp_iff.mpr one_pos)).trans hx
  have hx₂ : exp 1 < log x := (lt_log_iff_exp_lt hx₀).mpr hx
  have h₁ := (exp_pos 1).trans hx₂
  have h₂ := Real.log_pos ((one_lt_exp_iff.mpr one_pos).trans hx₂)
  have h₃ : 0 < log (log (exp (exp 1)+x)) :=
    h₂.trans_le (log_le_log h₁ (log_le_log hx₀ (le_add_of_nonneg_left (exp_pos _).le)))
  have h₄ : 0 < log (exp 1+x) :=
    h₁.trans_le (log_le_log hx₀ (le_add_of_nonneg_left (exp_pos _).le))
  have hf : iterFactor q 2 x = log x * (log (log x))^q := by
    rw [iterFactor, iterFactor, iterFactor, logFloor_eq hx₁.le, logFloor_eq hx₂.le,
      Real.rpow_sub h₂, Real.rpow_one, mul_div_cancel₀ _ h₂.ne']
  rw [iterWeight_factor, hf, doubleWeight, Real.div_rpow h₃.le h₂.le]
  field_simp

theorem Data.double_to_iter (hw : Data (doubleWeight q) r u₀ u₁)
    (hs' : s < r) : Data (iterWeight q 1) s u₀ u₁ := by
  have ht := (iterWeight_double_ratio q).const_mul s
  rw [mul_one] at ht
  have hf : Tendsto freq atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  apply hw.of_eventually_le
  filter_upwards [hf.eventually (ht.eventually_lt_const hs')] with n hn
  have hp : 0 < freq n := by unfold freq; positivity
  have hp₁ : 0 < log (exp 1 + freq n) :=
    log_pos ((one_lt_exp_iff.mpr one_pos).trans (lt_add_of_pos_right _ hp))
  have hp₂ : 0 < log (log (exp (exp 1) + freq n)) := by
    apply Real.log_pos
    apply (lt_log_iff_exp_lt (by positivity)).mpr
    exact (exp_lt_exp.mpr (one_lt_exp_iff.mpr one_pos)).trans (lt_add_of_pos_right _ hp)
  have hd : 0 < doubleWeight q (freq n) := by unfold doubleWeight; positivity
  change s * (iterWeight q 1 (freq n) / doubleWeight q (freq n)) < r at hn
  rw [← mul_div_assoc] at hn
  exact ((div_lt_iff₀ hd).mp hn).le

theorem double_radius_lower (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hw : Data (doubleWeight q) r u₀ u₁) (hb : unbounded T u)
    (hq : 1 < q) (hc : 0 < c) (hc' : c * doubledEnergy u 0 < 4*r * (2/(q-1))) :
    (∀ᶠ h in 𝓝[>] (0:ℝ), c < h * (log (log (I T u h)))^(q-1)) ∧
    ∀ B : ℝ, ∃ᶠ h in 𝓝[>] (0:ℝ), h < T ∧ B < M u (T-h) ∧
      c < h * (log (log (M u (T-h))))^(q-1) := by
  have hd := sub_pos.mpr hq
  have hD : 0 < 2/(q-1) := by positivity
  obtain ⟨s,hs,hs'⟩ := exists_between
    ((div_lt_iff₀' (by norm_num : (0:ℝ) < 4)).mpr ((div_lt_iff₀ hD).mpr hc'))
  have hs'' := (div_lt_iff₀ hD).mp ((div_lt_iff₀' (by norm_num : (0:ℝ) < 4)).mp hs)
  have ht := hw.double_to_iter hs'
  refine ⟨iter_radius_integral hu hT ht hb hq hc ?_, iter_radius_peaks hu hT ht hb hq hc hs''⟩
  simpa only [iterSlope, ite_eq_right one_ne_zero, Real.one_rpow, mul_one] using hs''

#print axioms iterWeight_double_ratio
#print axioms Data.double_to_iter
#print axioms double_radius_lower

end Kirchhoff.Sharp
