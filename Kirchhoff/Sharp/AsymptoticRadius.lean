module

public import Kirchhoff.Sharp.AsymptoticPeaks
public import Kirchhoff.Sharp.Threshold

@[expose] public section

/-!
# Bounds on admissible radii from a physical clock

For an arbitrary eventually positive nondecreasing weight the upper
bound on the remaining time already bounds the radius. This argument
requires no lower estimate on any individual Fourier coefficient.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {T r x₀ C : ℝ} {φ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

theorem data_radius_le_of_tail_upper (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hw : Data φ r u₀ u₁) (hb : unbounded T u)
    (hp : 0 < φ x₀) (hm : MonotoneOn φ (Ici x₀)) (hC : 0 < C)
    (hclock : ∀ᶠ h in 𝓝[>] (0:ℝ), h ≤ C * continuousTail φ (M u (T-h))) :
    r ≤ C * max (doubledEnergy u 0 + 1) 2 := by
  by_contra! hlt
  have h₁ := (mul_le_mul_of_nonneg_left (le_max_left ..) hC.le).trans_lt hlt
  have h₂ := (mul_le_mul_of_nonneg_left (le_max_right ..) hC.le).trans_lt hlt
  rw [mul_comm] at h₂
  have hr := (mul_pos (by norm_num) hC).trans h₂
  have hf := continuous_peaks hu hT hr hw hb hp hm hC h₁ h₂ 0
  obtain ⟨_, ⟨_, _, _, _, hsmall⟩, hlarge⟩ := (hf.and_eventually hclock).exists
  exact hsmall.not_ge hlarge

/-- All admissible radii obey the estimate, whether or not the series
converges at its abscissa. The smooth orbit has the same bound. -/
theorem radius_le_of_tail_upper (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hb : unbounded T u) (hp : 0 < φ x₀) (hm : MonotoneOn φ (Ici x₀)) (hC : 0 < C)
    (hclock : ∀ᶠ h in 𝓝[>] (0:ℝ), h ≤ C * continuousTail φ (M u (T-h))) :
    IsLUB (radii φ u₀ u₁) (radius φ u₀ u₁) ∧
    radius φ u₀ u₁ ≤ C * max (doubledEnergy u 0 + 1) 2 ∧
    ∀ t ∈ Ico 0 T, radius φ (u t) (velocity u t) ≤ C * max (doubledEnergy u 0 + 1) 2 := by
  have hupper : C * max (doubledEnergy u 0 + 1) 2 ∈ upperBounds (radii φ u₀ u₁) :=
    fun _ hw => data_radius_le_of_tail_upper hu hT hw.2 hb hp hm hC hclock
  have h₀ : Data φ 0 (u 0) (velocity u 0) := by
    have hs := ((valid hu hT).energy 0 ⟨le_rfl,hT⟩).summable
    simpa only [Data, Flow.e, Flow.physical, mul_zero, zero_mul, exp_zero, one_mul,
      add_comm (coeff (velocity u 0) _ ^ 2)] using hs
  have hne : (radii φ u₀ u₁).Nonempty :=
    ⟨0, le_rfl, (data_iff_initial hu ⟨le_rfl,hT⟩ φ 0).mp h₀⟩
  have hlub : IsLUB (radii φ u₀ u₁) (radius φ u₀ u₁) :=
    isLUB_csSup hne ⟨_,hupper⟩
  refine ⟨hlub, hlub.2 hupper, fun t ht => ?_⟩
  rw [radius_eq_initial hu ht φ]
  exact hlub.2 hupper

#print axioms data_radius_le_of_tail_upper
#print axioms radius_le_of_tail_upper

end Kirchhoff.Sharp
