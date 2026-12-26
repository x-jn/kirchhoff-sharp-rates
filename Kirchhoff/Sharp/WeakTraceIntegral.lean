module

public import Kirchhoff.Sharp.WeakTraceBound
public import Kirchhoff.Sharp.WeakTraceWeighted
public import Kirchhoff.Sharp.WeakTraceRadius
public import Kirchhoff.Sharp.Integral

@[expose] public section

/-!
# Terminal spectral data and the accumulated mass

A sequence of bounds on the accumulated mass controls the terminal radius
with the same constant as the associated instantaneous estimate. The
one-sided derivative of the mass primitive suffices for this transfer.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary Escape
open scoped Topology

variable {T γ b r B τ : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ} {p q : ℕ → ℝ}

private theorem integral_at_scale (hu : SmoothSolution u T u₀ u₁)
    (hT : 0 < T) (hγ : 0 < γ) (hγ' : γ < 1) (hB : 0 < B)
    (hm : ∀ᶠ d in 𝓝[>] (0:ℝ), B * rate γ b d ≤ M u (T-d))
    (hτ : τ < B^2 / ((1+γ)/(1-γ))) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), τ * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) d ≤ I T u d := by
  have hp := sub_pos.mpr hγ'
  have hk : 0 < (1+γ)/(1-γ) := by positivity
  refine mass_integral_lower (valid hu hT) hk hB.le ?_ hτ
  have he : profileTime (((1+γ)/(1-γ)+1)/2) ((2*b/(1-γ))/2) = rate γ b := by
    funext x
    rw [profileTime, rate, show -(((1+γ)/(1-γ)+1)/2) = -1/(1-γ) by field_simp; ring,
      show (2*b/(1-γ))/2 = b/(1-γ) by ring]
  rw [he]
  exact hm

theorem TracePair.terminal_integral_scale (h : TracePair T u p q) (hu : SmoothSolution u T u₀ u₁)
    (hT : 0 < T) (hγ : 0 < γ) (hγ' : γ < 1)
    (hr : 0 < r) (hw : TerminalData (weight γ b) r p q)
    {a A : ℝ} (ha : 0 < a) (ha' : a < escapedMass p q (doubledEnergy u 0)) (hA : 0 < A)
    (hs : (terminalSlope p q (doubledEnergy u 0))/(2*r) < A^(γ-1) * (1/(1-γ):ℝ)^b)
    (hτ : τ < a*A^2 / ((1+γ)/(1-γ))) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), τ * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) d ≤ I T u d := by
  have hm := h.pointwise_scale hu hT ha ha' hγ hγ' hr hw A hA hs
  apply integral_at_scale hu hT hγ hγ' (mul_pos (sqrt_pos.mpr ha) hA)
  · filter_upwards [hm] with d hd
    rw [mul_assoc]
    exact hd.1
  · rw [mul_pow,sq_sqrt ha.le]
    exact hτ

private theorem peak_of_integral_upper (hu : SmoothSolution u T u₀ u₁)
    (hT : 0 < T) (hγ : 0 < γ) (hγ' : γ < 1) (hB : 0 < B)
    (hI : ∃ᶠ d in 𝓝[>] (0:ℝ), I T u d ≤
      (B^2 / ((1+γ)/(1-γ))) * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) d)
    {A : ℝ} (hA : B < A) :
    ∃ᶠ d in 𝓝[>] (0:ℝ), M u (T-d) ≤ A * rate γ b d := by
  let k := (1+γ)/(1-γ)
  have hp := sub_pos.mpr hγ'
  have hk : 0 < k := by unfold k; positivity
  have hlt : B^2/k < A^2/k := div_lt_div_of_pos_right
    (pow_lt_pow_left₀ hA hB.le (by decide : 2 ≠ 0)) hk
  obtain ⟨L,hL,hL'⟩ := exists_between hlt
  by_contra hf
  have hm := (not_frequently.mp hf).mono fun _ hh => (lt_of_not_ge hh).le
  have hh := integral_at_scale hu hT hγ hγ' (hB.trans hA) hm hL'
  obtain ⟨d,hd,hd',hr⟩ := (hI.and_eventually
    (hh.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1))))).exists
  exact (mul_lt_mul_of_pos_right hL (profileTime_pos k (2*b/(1-γ)) hr.1 hr.2)).not_ge
    (hd'.trans hd)

theorem TracePair.terminal_radius_integral_at (h : TracePair T u p q) (hu : SmoothSolution u T u₀ u₁)
    (hT : 0 < T) {ω : ℝ} (hω : StiffnessRate T u ω)
    (hb : unbounded T u) (hγ : 0 < γ) (hγ' : γ < 1) (hB : 0 < B)
    (hI : ∃ᶠ d in 𝓝[>] (0:ℝ), I T u d ≤
      (B^2 / ((1+γ)/(1-γ))) * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) d)
    (hr : 0 < r) (hw : TerminalData (weight γ b) r p q) :
    r ≤ terminalBound γ b B (escapedMass p q (doubledEnergy u 0)) ω := by
  let m := escapedMass p q (doubledEnergy u 0)
  have hg := h.defect_of_critical hu hT hb (hw.critical_power_log hγ hr)
  have hm : 0 < m := escapedMass_pos hg
  have hp := sub_pos.mpr hγ'
  have hi : Tendsto (fun A : ℝ => A) (𝓝[>] B) (𝓝 B) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun A => terminalBound γ b A m ω) (𝓝[>] B)
      (𝓝 (terminalBound γ b B m ω)) := by
    unfold terminalBound
    have hv := (hi.div_const √m).rpow_const (p := γ-1) (Or.inl (by positivity))
    exact tendsto_const_nhds.div ((hv.mul_const ((1/(1-γ):ℝ)^b)).const_mul 2) (by positivity)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with A hA
  exact h.terminal_radius_le_at hu hT hω hg hγ hγ' (hB.trans hA)
    (peak_of_integral_upper hu hT hγ hγ' hB hI hA) hw

theorem TracePair.terminal_radius_integral (h : TracePair T u p q) (hu : SmoothSolution u T u₀ u₁)
    (hT : 0 < T) (hb : unbounded T u) (hγ : 0 < γ) (hγ' : γ < 1) (hB : 0 < B)
    (hI : ∃ᶠ d in 𝓝[>] (0:ℝ), I T u d ≤
      (B^2 / ((1+γ)/(1-γ))) * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) d)
    (hr : 0 < r) (hw : TerminalData (weight γ b) r p q) :
    r ≤ terminalBound γ b B (escapedMass p q (doubledEnergy u 0)) (terminalSlope p q (doubledEnergy u 0)) := by
  exact h.terminal_radius_integral_at hu hT (h.stiffness_rate hu hT) hb hγ hγ' hB hI hr hw

end Kirchhoff.Sharp

#print axioms Kirchhoff.Sharp.TracePair.terminal_integral_scale
#print axioms Kirchhoff.Sharp.TracePair.terminal_radius_integral
