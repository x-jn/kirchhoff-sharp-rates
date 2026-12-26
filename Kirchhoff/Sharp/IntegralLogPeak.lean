module

public import Kirchhoff.Sharp.Integral

@[expose] public section

/-!
# Logarithmically enhanced relative peaks

The ratio log I / log(1/h) is bounded from below. It can diverge
without any violation of the necessary integral bound. A derivative
test applied to log I / log(1/h)^d for d < 1 retains this ratio on the
right side of a frequent lower bound for the second moment.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

/-- The integrated moment with the log factor used at the borderline
fractional order. -/
def logBudget (I h : ℝ) : ℝ := I * (log I / log (1/h))

variable {X : Flow} {T k q B d : ℝ}

private theorem log_lower (hk : 0 < k) (hB : 0 < B)
    (hi : ∀ᶠ h in 𝓝[>] (0:ℝ), B * profileTime k q h ≤ X.F (T-h)) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), k/2 ≤ log (X.F (T-h)) / log (1/h) := by
  filter_upwards [hi, Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1),
    (profile_log_ratio hB k q).eventually_const_lt (half_lt_self hk)]
    with h hh h₀ h₁
  have hL := Real.log_pos ((one_lt_div h₀.1).mpr h₀.2)
  apply h₁.le.trans
  exact div_le_div_of_nonneg_right
    (log_le_log (mul_pos hB (profileTime_pos k q h₀.1 h₀.2)) hh) hL.le

private theorem log_aux_deriv {h I M : ℝ}
    (hh : 0 < h) (hL : 0 < log (1/h)) (hI : 0 < I)
    (hb : h * M ≤ d * logBudget I h) :
    0 ≤ -(profileTime (0+1) (-d) h * (0 + (-d)/log (1/h))) * log I +
      profileTime 0 (-d) h * (-M / I) := by
  have h₀ : 0 < log (1/h) ^ (-d:ℝ) := Real.rpow_pos_of_pos hL _
  unfold logBudget at hb
  simp only [profileTime, zero_add, neg_zero, Real.rpow_zero, one_mul, Real.rpow_neg_one]
  field_simp at hb ⊢
  linarith only [mul_le_mul_of_nonneg_left hb h₀.le]

theorem log_relative_mass_frequent_at (hv : X.Valid T) (hk : 0 < k) (hB : 0 < B)
    (hi : ∀ᶠ h in 𝓝[>] (0:ℝ), B * profileTime k q h ≤ X.F (T-h)) (hd : d < 1) :
    (∀ᶠ h in 𝓝[>] (0:ℝ), (k/2*B) * profileTime k q h ≤ logBudget (X.F (T-h)) h) ∧
    ∃ᶠ h in 𝓝[>] (0:ℝ), d * logBudget (X.F (T-h)) h < h * X.M2 (T-h) := by
  have hlog := log_lower hk hB hi
  constructor
  · filter_upwards [hi, hlog, Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)]
      with h hh hl h₀
    have hp := mul_pos hB (profileTime_pos k q h₀.1 h₀.2)
    rw [logBudget, mul_assoc, mul_comm (X.F _)]
    exact mul_le_mul hl hh hp.le ((half_pos hk).le.trans hl)
  by_contra hf
  let f := fun h : ℝ => profileTime 0 (-d) h * log (X.F (T-h))
  have hderiv : ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ y, HasDerivAt f y h ∧ 0 ≤ y := by
    filter_upwards [mass_deriv hv, hi, not_frequently.mp hf,
      Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with h hh hl hu h₀
    have hI := (mul_pos hB (profileTime_pos k q h₀.1 h₀.2)).trans_le hl
    have hL := Real.log_pos ((one_lt_div h₀.1).mpr h₀.2)
    exact ⟨_, (profileTime_deriv (p := 0) (q := -d) h₀.1 h₀.2).fun_mul (hh.log hI.ne'),
      log_aux_deriv h₀.1 hL hI (not_lt.mp hu)⟩
  obtain ⟨C, hC⟩ := primitive_bdd_near_zero hderiv
  have ht := ((tendsto_rpow_atTop (sub_pos.mpr hd)).comp
    log_inv_tendsto).const_mul_atTop (half_pos hk)
  obtain ⟨h, hb, hl, hh, he⟩ := (hC.and (hlog.and
    ((log_inv_tendsto.eventually (eventually_gt_atTop 0)).and
      (ht.eventually (eventually_gt_atTop C))))).exists
  apply he.not_ge
  apply le_trans _ hb
  apply (mul_le_mul_of_nonneg_right hl (Real.rpow_pos_of_pos hh (1-d)).le).trans_eq
  unfold f
  rw [profileTime, neg_zero, Real.rpow_zero, one_mul, show (-d:ℝ) = (1-d) - 1 by ring,
    Real.rpow_sub_one hh.ne']
  ring

theorem log_relative_mass_frequent (hv : X.Valid T) (hk : 0 < k) (hB : 0 < B)
    (hi : ∀ᶠ h in 𝓝[>] (0:ℝ), B * profileTime k q h ≤ X.F (T-h)) :
    (∀ᶠ h in 𝓝[>] (0:ℝ), (k/2*B) * profileTime k q h ≤ logBudget (X.F (T-h)) h) ∧
    ∃ᶠ h in 𝓝[>] (0:ℝ), 1/2 * logBudget (X.F (T-h)) h < h * X.M2 (T-h) :=
  log_relative_mass_frequent_at hv hk hB hi (by norm_num : (1:ℝ)/2 < 1)

#print axioms log_relative_mass_frequent_at
#print axioms log_relative_mass_frequent

end Kirchhoff.Sharp
