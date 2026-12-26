module

public import Kirchhoff.Sharp.NecessaryRates

@[expose] public section

/-!
# Spectral radius bounds from the physical rate

An independent obstruction to an infinite initial radius follows from
the explicit dependence of the universal estimates on the chosen radius.
No transfer of lower bounds on individual Fourier packets is involved.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Filter Set Necessary
open scoped Topology

variable {E T γ b r C : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

theorem radiusThreshold_tendsto (hE : 0 < E) (hγ : 0 < γ) (hγ' : γ < 1) (b : ℝ) :
    Tendsto (radiusThreshold E γ b) atTop atTop := by
  let k := (1+γ)/(1-γ)
  have h₀ := sub_pos.mpr hγ'
  have hk : 0 < k := by unfold k; positivity
  have hw : Tendsto (fun r : ℝ => 4*r*(1/(1-γ):ℝ)^b) atTop atTop :=
    (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 4)).atTop_mul_const
      (by positivity : 0 < (1/(1-γ):ℝ)^b)
  exact ((tendsto_rpow_atTop (add_pos hk zero_lt_one)).comp hw).const_mul_atTop
    (by positivity : 0 < (k/E)^k)

/-- A direct quantitative bound on every admissible initial radius
from an eventual upper estimate for the mass. -/
theorem rate_bounds_radius (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hγ : 0 < γ) (hγ' : γ < 1) (hr : 0 < r) (hw : Data (weight γ b) r u₀ u₁)
    (hb : unbounded T u)
    (hc : ∀ᶠ h in 𝓝[>] (0:ℝ), M u (T-h) ≤ C * rate γ b h) :
    √((1+γ)/(1-γ)*radiusThreshold (doubledEnergy u 0) γ b r) ≤ C := by
  by_contra! hlt
  have hf := (necessary_rates hu hT hγ hγ' hr hw hb).2.2 C hlt
  exact hf (hc.mono fun _ hx => hx.not_gt)

theorem integral_bounds_radius (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hγ : 0 < γ) (hγ' : γ < 1) (hr : 0 < r) (hw : Data (weight γ b) r u₀ u₁)
    (hb : unbounded T u)
    (hc : ∀ᶠ h in 𝓝[>] (0:ℝ),
      I T u h ≤ C * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) h) :
    radiusThreshold (doubledEnergy u 0) γ b r ≤ C := by
  by_contra! hlt
  obtain ⟨c,hc₁,hc₂⟩ := exists_between hlt
  have hf := (necessary_rates hu hT hγ hγ' hr hw hb).2.1 c hc₂
  obtain ⟨h,h₁,h₂,h₃⟩ := (hf.and (hc.and
    (eventually_mem_set.mpr (Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1))))).exists
  exact (mul_lt_mul_of_pos_right hc₁ (profileTime_pos _ _ h₃.1 h₃.2)).not_ge (h₁.trans h₂)

/-- Infinite initial radius forces divergence of the normalized integral
and unboundedness of the normalized mass along a sequence. -/
theorem every_radius_growth (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hγ : 0 < γ) (hγ' : γ < 1)
    (hw : ∀ r > 0, Data (weight γ b) r u₀ u₁) (hb : unbounded T u) :
    (∀ c : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ),
      c * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) h ≤ I T u h) ∧
    (∀ c : ℝ, ∃ᶠ h in 𝓝[>] (0:ℝ), c * rate γ b h < M u (T-h)) := by
  have h₀ := sub_pos.mpr hγ'
  have hk : 0 < (1+γ)/(1-γ) := by positivity
  have he : 0 < doubledEnergy u 0 := (valid hu hT).E_pos hb
  have hB := radiusThreshold_tendsto he hγ hγ' b
  constructor
  · intro c
    obtain ⟨r,hr,hr'⟩ := ((eventually_gt_atTop (0:ℝ)).and
      (hB.eventually (eventually_gt_atTop c))).exists
    exact (necessary_rates hu hT hγ hγ' hr (hw r hr) hb).2.1 c hr'
  · intro c
    have hM := Real.tendsto_sqrt_atTop.comp (hB.const_mul_atTop hk)
    obtain ⟨r,hr,hr'⟩ := ((eventually_gt_atTop (0:ℝ)).and
      (hM.eventually (eventually_gt_atTop c))).exists
    exact (necessary_rates hu hT hγ hγ' hr (hw r hr) hb).2.2 c hr'

#print axioms radiusThreshold_tendsto
#print axioms rate_bounds_radius
#print axioms integral_bounds_radius
#print axioms every_radius_growth

end Kirchhoff.Sharp
