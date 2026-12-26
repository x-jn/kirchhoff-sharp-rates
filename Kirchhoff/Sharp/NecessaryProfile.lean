module

public import Kirchhoff.Sharp.AsymptoticClock
public import Kirchhoff.Sharp.Integral

@[expose] public section

/-!
# A logarithmically corrected lower comparison profile

The same cutoff works for the spectral and differential inequalities.
The factor P^b is the limit of the ratio of the two logarithms raised
to b. It appears even for negative b.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Filter Set
open scoped Topology

variable {γ b A B E z h : ℝ}

theorem rate_profile_eq (hγ : γ < 1) (b : ℝ) :
    profileTime (((1+γ)/(1-γ)+1)/2) ((2*b/(1-γ))/2) = rate γ b := by
  have hd := sub_pos.mpr hγ
  funext x
  rw [profileTime, rate, show -(((1+γ)/(1-γ)+1)/2) = -1/(1-γ) by field_simp; ring,
    show (2*b/(1-γ))/2 = b/(1-γ) by ring]

private theorem profile_step (k q : ℝ) (hh : 0 < h) :
    profileTime k q h = h * profileTime (k+1) q h := by
  rw [profileTime, profileTime, show -(k+1) = -k-1 by ring, Real.rpow_sub_one hh.ne']
  field_simp

/-- Limiting ratio of the spectral budget at the moving cutoff to the
comparison profile. -/
theorem cutoff_ratio (hγ : 0 < γ) (hγ' : γ < 1) (b z : ℝ) (hA : 0 < A) :
    let k := (1+γ)/(1-γ)
    let q := 2*b/(1-γ)
    Tendsto (fun h => z * (A*rate γ b h) * weight γ b (A*rate γ b h) / profileTime k q h)
      (𝓝[>] (0:ℝ)) (𝓝 (z*A^2 * (A^(γ-1)*(1/(1-γ):ℝ)^b))) := by
  apply ((weight_ratio hγ hγ' b hA).const_mul (z*A^2)).congr'
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1),
    (rate_tendsto hγ' b).eventually (eventually_gt_atTop 0)] with h hh hr
  have hs := profileTime_sq ((1+γ)/(1-γ)) (2*b/(1-γ)) hh.1 hh.2
  rw [rate_profile_eq hγ' b] at hs
  rw [profile_step _ _ hh.1, ← hs]
  have h₀ := hh.1
  field_simp

/-- Sufficient numerical conditions for the shifted barrier argument. -/
theorem barrier_profile (hγ : 0 < γ) (hγ' : γ < 1) (hA : 0 < A)
    (h₁ : E*A^2 < B*((1+γ)/(1-γ)))
    (h₂ : B < z*A^2 * (A^(γ-1)*(1/(1-γ):ℝ)^b)) (C : ℝ) :
    let k := (1+γ)/(1-γ)
    let q := 2*b/(1-γ)
    let H := fun h => B * profileTime k q h
    let G := fun h => B * (profileTime (k+1) q h * (k + q/log (1/h)))
    ∀ᶠ h in 𝓝[>] (0:ℝ), HasDerivAt H (-G h) h ∧
      H h ≤ z * (A * rate γ b h) * weight γ b (A * rate γ b h) ∧
      E * (A * rate γ b h)^2 + C ≤ G h := by
  let k := (1+γ)/(1-γ)
  let q := 2*b/(1-γ)
  have h₀ := sub_pos.mpr hγ'
  have hk : 0 < k := by unfold k; positivity
  have hg := (cutoff_ratio hγ hγ' b z hA).eventually_const_lt h₂
  have hc := ((profileTime_tendsto (add_pos hk zero_lt_one) q).const_div_atTop C).const_add
    (E*A^2)
  rw [add_zero] at hc
  have hG := hc.eventually_lt ((profileTime_factor k q).const_mul B) h₁
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1), hg, hG] with h hh hg' hG'
  refine ⟨?_, ((lt_div_iff₀ (profileTime_pos k q hh.1 hh.2)).mp hg').le, ?_⟩
  · apply ((profileTime_deriv (p := k) (q := q) hh.1 hh.2).const_mul B).congr_deriv
    exact mul_neg _ _
  · have hs := profileTime_sq k q hh.1 hh.2
    rw [rate_profile_eq hγ' b] at hs
    have hT := profileTime_pos (k+1) q hh.1 hh.2
    have hG'' := mul_lt_mul_of_pos_right hG' hT
    rw [add_mul, div_mul_cancel₀ _ hT.ne'] at hG''
    change E * (A * rate γ b h)^2 + C ≤ B * (profileTime (k+1) q h * (k + q/log (1/h)))
    rw [mul_pow, hs]
    linarith only [hG'']

#print axioms rate_profile_eq
#print axioms cutoff_ratio
#print axioms barrier_profile

end Kirchhoff.Sharp
