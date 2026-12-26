module

public import Kirchhoff.Sharp.Clock
public import Kirchhoff.Sharp.InverseBasic
public import Kirchhoff.Gevrey.Necessary

@[expose] public section
noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {a T σ : ℝ} {w d : ℕ → ℝ} {u : ℝ → ℝ → ℝ} {i : ℝ → ℕ}

theorem sqrt_Z (u : ℝ → ℝ → ℝ) (t : ℝ) : √(Z (1/2) u t) = M u t := by
  unfold M massSq Z
  rw [show (1:ℝ)/2+1/2 = 1 by norm_num, add_comm]

namespace Bands

theorem remaining (h : Bands a w T u d i) (hT : 0 < T) :
    Comparable (𝓝[<] T) (fun t => T-t) (fun t => tail w (i t)) := by
  obtain ⟨c, hc, C, hC, ht⟩ := h.clock
  exact ⟨c,hc,C,hC,(show ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T from Ico_mem_nhdsLT hT).mono fun t h₀ =>
    ht _ _ (Ico_subset_Icc_self (h.covers t h₀))⟩

theorem frequency (h : Bands a w T u d i) (ha : 1 < a) :
    Tendsto (fun t => a ^ i t) (𝓝[<] T) atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt ha).comp h.limit

theorem moment (h : Bands a w T u d i) (hT : 0 < T) (hσ : 0 < σ) :
    Comparable (𝓝[<] T) (Z σ u) (fun t => (a ^ i t) ^ (4 * σ)) := by
  obtain ⟨c, hc, C, hC, ht⟩ := h.moments _ hσ
  exact ⟨c,hc,C,hC,(show ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T from Ico_mem_nhdsLT hT).mono ht⟩

/-- The conventional mass is the square root of the moment of order one half. -/
theorem mass (h : Bands a w T u d i) (ha : 1 < a) (hT : 0 < T) :
    Comparable (𝓝[<] T) (M u) (fun t => a ^ i t) := by
  obtain ⟨c,hc,C,hC,ht⟩ := h.moment hT (σ := 1/2) (by norm_num)
  refine ⟨√c,Real.sqrt_pos.mpr hc,√C,Real.sqrt_pos.mpr hC,?_⟩
  filter_upwards [ht] with t h₀
  rw [show (4:ℝ)*(1/2) = 2 by norm_num, Real.rpow_two] at h₀
  have hp := pow_nonneg (zero_lt_one.trans ha).le (i t)
  have hl := Real.sqrt_le_sqrt h₀.1
  have hu := Real.sqrt_le_sqrt h₀.2
  rw [Real.sqrt_mul hc.le, Real.sqrt_sq hp, sqrt_Z] at hl
  rw [Real.sqrt_mul hC.le, Real.sqrt_sq hp, sqrt_Z] at hu
  exact ⟨hl,hu⟩

theorem mass_limit (h : Bands a w T u d i) (ha : 1 < a) (hT : 0 < T) :
    Tendsto (M u) (𝓝[<] T) atTop := by
  obtain ⟨c,hc,_,_,ht⟩ := h.mass ha hT
  exact tendsto_atTop_mono' _ (ht.mono fun _ hh => hh.1) ((h.frequency ha).const_mul_atTop hc)

end Bands
end Kirchhoff.Sharp
