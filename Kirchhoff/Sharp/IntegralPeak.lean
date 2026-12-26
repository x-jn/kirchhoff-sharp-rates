module

public import Kirchhoff.Sharp.Integral
public import Kirchhoff.Sharp.NecessaryProfile

@[expose] public section

/-!
# Relative peaks of the second moment

A lower growth bound for an integral implies a relative bound for its
derivative on a set of times accumulating at the endpoint. This estimate
is useful even when the integral grows much faster than the lower bound.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {X : Flow} {T k d q B γ b α ε : ℝ}

/-- The times depend on the rate exponent and the relative constant.
They are chosen before the fractional moment order. -/
theorem relative_mass_frequent (hv : X.Valid T) (hB : 0 < B) (hd : d < k)
    (hi : ∀ᶠ h in 𝓝[>] (0:ℝ), B * profileTime k q h ≤ X.F (T-h)) :
    ∃ᶠ h in 𝓝[>] (0:ℝ), d * X.F (T-h) < h * X.M2 (T-h) := by
  by_contra hbad
  let K := fun h : ℝ => h^d * X.F (T-h)
  have hm : ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ y, HasDerivAt K y h ∧ 0 ≤ y := by
    filter_upwards [not_frequently.mp hbad, mass_deriv hv, self_mem_nhdsWithin] with h hn hf hh
    have hh' : 0 < h := hh
    refine ⟨_, ((hasDerivAt_id' h).rpow_const (p := d) (.inl hh'.ne')).fun_mul hf, ?_⟩
    have h₁ := mul_le_mul_of_nonneg_left (not_lt.mp hn) (Real.rpow_pos_of_pos hh' (d-1)).le
    have h₂ : h^(d-1)*h = h^d := by rw [Real.rpow_sub_one hh'.ne', div_mul_cancel₀ _ hh'.ne']
    rw [← h₂]
    linarith only [h₁]
  obtain ⟨C, hC⟩ := primitive_bdd_near_zero hm
  have hl := ((profileTime_tendsto (sub_pos.mpr hd) q).const_mul_atTop hB).eventually
    (eventually_gt_atTop C)
  obtain ⟨h, h₁, h₂, h₃, h₄⟩ := (hi.and (hC.and (hl.and
    (eventually_mem_set.mpr (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0))))).exists
  have hh : 0 < h := h₄
  apply h₃.not_ge
  apply le_trans _ h₂
  apply le_trans _ (mul_le_mul_of_nonneg_left h₁ (Real.rpow_pos_of_pos hh d).le)
  rw [profileTime, profileTime, mul_left_comm (h^d) B, ← mul_assoc (h^d),
    ← Real.rpow_add hh, show d + -k = -(k-d) by ring]

theorem profileTime_rate_sq (hγ : γ < 1) (b : ℝ) {h : ℝ} (hh : 0 < h) (hl : h < 1) :
    profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) h = h * rate γ b h ^ 2 := by
  rw [← rate_profile_eq hγ b, profileTime_sq _ _ hh hl, profileTime, profileTime,
    show -((1+γ)/(1-γ)+1) = -((1+γ)/(1-γ))-1 by ring, Real.rpow_sub_one hh.ne']
  field_simp

private theorem weight_moment_mono (hα : 1-γ < α ∨ (1-γ = α ∧ 0 ≤ b)) :
    ∃ x₀ > 0, MonotoneOn (weight (α+γ-1) b) (Ici x₀) := by
  rcases hα with hα | ⟨hα, hb⟩
  · exact weight_mono (by linarith : 0 < α+γ-1) b
  · rw [show α+γ-1 = 0 by linarith only [hα]]
    refine ⟨1, one_pos, ?_⟩
    intro x hx y _ hxy
    exact weight_le_of_log le_rfl (zero_lt_one.trans_le hx) hxy
      (by rw [zero_mul]; exact neg_nonpos.mpr hb)

private theorem weight_moment_eq (α γ b : ℝ) {x : ℝ} (hx : 0 < x) :
    weight (α+γ-1) (b+1) x = x^α * (weight γ b x / x) * log (exp 1+x) := by
  rw [weight, weight, Real.rpow_sub_one hx.ne', Real.rpow_add hx,
    Real.rpow_add_one (log_shift_pos hx).ne']
  ring

/-- A factor of log(e+x) in the moment comparison allows logarithmic
exponents down to −1 when the power is exactly critical. -/
theorem weight_moment_floor (hγ : 0 < γ) (hγ' : γ < 1) (hε : 0 < ε)
    (hα : 1-γ < α ∨ (1-γ = α ∧ -1 ≤ b)) :
    ∃ c > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x : ℝ, ε * rate γ b h ≤ x →
      c * h * rate γ b h ^ α * log (1/h) * x^2 ≤ x * weight γ b x * x^α * log (exp 1+x) := by
  have hα' : 1-γ < α ∨ (1-γ = α ∧ 0 ≤ b+1) :=
    hα.imp_right fun h => ⟨h.1, by linarith only [h.2]⟩
  obtain ⟨x₀, _, hm⟩ := weight_moment_mono hα'
  let P := 1/(1-γ)
  have hp : 0 < P := one_div_pos.mpr (sub_pos.mpr hγ')
  let L := ε^(γ-1) * P^b
  have hl : 0 < L := by unfold L; positivity
  refine ⟨ε^α * (L/2) * (P/2), by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, (rate_tendsto hγ' b).eventually (eventually_gt_atTop 0),
    ((rate_tendsto hγ' b).const_mul_atTop hε).eventually (eventually_ge_atTop x₀),
    (weight_ratio hγ hγ' b hε).eventually_const_lt (half_lt_self hl),
    (shifted_rate_log_ratio hγ' b hε).eventually_const_lt (half_lt_self hp),
    log_inv_tendsto.eventually (eventually_gt_atTop 0)]
    with h hh hr hx hw hl' hlog x hx'
  have hh' : 0 < h := hh
  have hpos := mul_pos hε hr
  have hy := hpos.trans_le hx'
  have hh₀ : ε^α * (L/2) * (P/2) * h * rate γ b h ^ α * log (1/h) ≤
      weight (α+γ-1) (b+1) (ε * rate γ b h) := by
    rw [weight_moment_eq α γ b hpos]
    have ha := mul_le_mul_of_nonneg_left ((lt_div_iff₀ hh').mp hw).le
      (Real.rpow_pos_of_pos hpos α).le
    have hb := (lt_div_iff₀ hlog).mp hl'
    apply le_trans _ (mul_le_mul ha hb.le (by positivity) (by
      exact mul_nonneg (Real.rpow_pos_of_pos hpos α).le
        (div_pos (weight_pos hpos γ b) hpos).le))
    rw [Real.mul_rpow hε.le hr.le]
    exact le_of_eq (by ring)
  apply (mul_le_mul_of_nonneg_right (hh₀.trans (hm hx (hx.trans hx') hx')) (sq_nonneg x)).trans_eq
  rw [weight_moment_eq α γ b hy]
  field_simp

#print axioms relative_mass_frequent
#print axioms weight_moment_floor

end Kirchhoff.Sharp
