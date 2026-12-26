module

public import Kirchhoff.Sharp.NecessarySupportScale
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

@[expose] public section

/-!
# The power-log cost on a multiplicative interval

After rescaling, the limiting cost is concave as a function of the
squared frequency. It suffices to verify affine minorants at both
endpoints. A uniform lower bound for the logarithmic factor works
for either sign of its exponent.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {γ b A B C D K u h z : ℝ}

private theorem square_power (hu : 0 < u) :
    (u^2)^((1+γ)/2) = u^(1+γ) := by
  rw [← Real.rpow_natCast_mul hu.le]
  push_cast
  rw [show 2 * ((1+γ)/2) = 1+γ by ring]

private theorem concave_cost (hγ : 0 < γ) (hγ' : γ < 1) (hA : 0 < A)
    (hK : 0 ≤ K) (hu : u ∈ Icc A B) (h₁ : C + D*A^2 ≤ K*A^(1+γ))
    (h₂ : C + D*B^2 ≤ K*B^(1+γ)) : C + D*u^2 ≤ K*u^(1+γ) := by
  have hu' := hA.trans_le hu.1
  have hB := hu'.trans_le hu.2
  rw [← square_power hA] at h₁
  rw [← square_power hB] at h₂
  rw [← square_power hu']
  have hx : u^2 ∈ Icc (A^2) (B^2) :=
    ⟨pow_le_pow_left₀ hA.le hu.1 2,pow_le_pow_left₀ hu'.le hu.2 2⟩
  obtain ⟨a,b,ha,hb,hab,he⟩ := Icc_subset_segment hx
  have hc := (Real.concaveOn_rpow (show 0 ≤ (1+γ)/2 by positivity)
    (by linarith only [hγ'])).2 (show A^2 ∈ Ici (0:ℝ) from sq_nonneg _)
      (show B^2 ∈ Ici (0:ℝ) from sq_nonneg _) ha hb hab
  rw [he] at hc
  simp only [smul_eq_mul] at he hc
  apply le_trans _ (mul_le_mul_of_nonneg_left hc hK)
  linarith only [mul_le_mul_of_nonneg_left h₁ ha,mul_le_mul_of_nonneg_left h₂ hb,
    congrArg (fun x => C*x) hab,congrArg (fun x => D*x) he]

private theorem cost_identity (hγ : γ < 1) (hu : 0 < u) (hh : 0 < h)
    (hl : 0 < log (1/h)) :
    z * (u * rate γ b h) * weight γ b (u * rate γ b h) =
      (z * (log (exp 1 + u * rate γ b h) / log (1/h)) ^ b * u^(1+γ)) *
        (h * rate γ b h ^ 2) := by
  have h₀ := (sub_pos.mpr hγ).ne'
  have hr : 0 < rate γ b h := by unfold rate; positivity
  have hr' : rate γ b h ^ γ = h * (log (1/h)^b)⁻¹ * rate γ b h := by
    have he : rate γ b h ^ (γ-1) = h * (log (1/h)^b)⁻¹ := by
      unfold rate
      rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul hh.le,
        ← Real.rpow_mul hl.le, show -1 / (1-γ) * (γ-1) = 1 by field_simp; ring,
        show b / (1-γ) * (γ-1) = -b by field_simp; ring, Real.rpow_one, Real.rpow_neg hl.le]
    rw [← he,Real.rpow_sub hr,Real.rpow_one,div_mul_cancel₀ _ hr.ne']
  rw [weight,Real.mul_rpow hu.le hr.le,hr',Real.rpow_add hu,Real.rpow_one,
    Real.div_rpow (log_shift_pos (mul_pos hu hr)).le hl.le,div_eq_mul_inv]
  ring

private theorem log_floor (hγ : γ < 1) (hA : 0 < A) (hB : 0 < B) (hz : 0 < z)
    (hK : K < z * (1/(1-γ):ℝ)^b) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ u ∈ Icc A B,
      K ≤ z * (log (exp 1 + u * rate γ b h) / log (1/h)) ^ b := by
  have hp := one_div_pos.mpr (sub_pos.mpr hγ)
  have hlim {x : ℝ} (hx : 0 < x) :=
    (((shifted_rate_log_ratio hγ b hx).rpow_const (p := b) (Or.inl hp.ne')).const_mul z)
      |>.eventually_const_lt hK
  filter_upwards [hlim hA,hlim hB,(rate_tendsto hγ b).eventually (eventually_gt_atTop 0),
    log_inv_tendsto.eventually (eventually_gt_atTop 0)] with h h₁ h₂ hr hl u hu
  have hu' := hA.trans_le hu.1
  have h₀ := div_pos (log_shift_pos (mul_pos hu' hr)) hl
  rcases le_total 0 b with hb|hb
  · apply h₁.le.trans
    apply mul_le_mul_of_nonneg_left _ hz.le
    apply Real.rpow_le_rpow (div_pos (log_shift_pos (mul_pos hA hr)) hl).le _ hb
    exact div_le_div_of_nonneg_right (log_le_log (by positivity)
      (add_le_add_right (mul_le_mul_of_nonneg_right hu.1 hr.le) _)) hl.le
  · apply h₂.le.trans
    apply mul_le_mul_of_nonneg_left _ hz.le
    apply Real.rpow_le_rpow_of_nonpos h₀ _ hb
    exact div_le_div_of_nonneg_right (log_le_log (by positivity)
      (add_le_add_right (mul_le_mul_of_nonneg_right hu.2 hr.le) _)) hl.le

/-- Checking both endpoints gives a uniform bound for the entire band. -/
theorem band_cost (hγ : 0 < γ) (hγ' : γ < 1) (hA : 0 < A) (hB : 0 < B)
    (hz : 0 < z)
    (h₁ : C + D*A^2 < z * (1/(1-γ):ℝ)^b * A^(1+γ))
    (h₂ : C + D*B^2 < z * (1/(1-γ):ℝ)^b * B^(1+γ)) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ∈ Icc (A * rate γ b h) (B * rate γ b h),
      C * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) h + D * x^2 * h ≤
        z * x * weight γ b x := by
  have h₀ := sub_pos.mpr hγ'
  obtain ⟨K,hK,hK'⟩ := exists_between (max_lt (show 0 < z * (1/(1-γ):ℝ)^b by positivity)
    (max_lt ((div_lt_iff₀ (Real.rpow_pos_of_pos hA (1+γ))).mpr h₁) ((div_lt_iff₀ (Real.rpow_pos_of_pos hB (1+γ))).mpr h₂)))
  obtain ⟨hK₀,hK₁⟩ := max_lt_iff.mp hK
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hK₁
  have h₁' := ((div_lt_iff₀ (Real.rpow_pos_of_pos hA (1+γ))).mp ha).le
  have h₂' := ((div_lt_iff₀ (Real.rpow_pos_of_pos hB (1+γ))).mp hb).le
  filter_upwards [log_floor hγ' hA hB hz hK',Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1),
    (rate_tendsto hγ' b).eventually (eventually_gt_atTop 0),
    log_inv_tendsto.eventually (eventually_gt_atTop 0)] with h hlog hh hr hl x hx
  let u := x / rate γ b h
  have hu : u ∈ Icc A B := ⟨(le_div_iff₀ hr).mpr hx.1,(div_le_iff₀ hr).mpr hx.2⟩
  have hu' := hA.trans_le hu.1
  have hc := (concave_cost hγ hγ' hA hK₀.le hu h₁' h₂').trans
    (mul_le_mul_of_nonneg_right (hlog u hu) (Real.rpow_pos_of_pos hu' (1+γ)).le)
  rw [show x = u * rate γ b h from (div_mul_cancel₀ _ hr.ne').symm,
    cost_identity hγ' hu' hh.1 hl,profileTime_rate_sq hγ' b hh.1 hh.2]
  apply le_trans _ (mul_le_mul_of_nonneg_right hc (mul_nonneg hh.1.le (sq_nonneg (rate γ b h))))
  exact le_of_eq (by ring)

#print axioms band_cost

end Kirchhoff.Sharp
