module

public import Kirchhoff.Sharp.WeakTracePacket
public import Kirchhoff.Sharp.WeakTraceOscillation

@[expose] public section

/-!
# Spectral localization under a terminal power-log weight

The lower edge of the band follows the necessary frequency scale.
The upper edge is a constant times the instantaneous norm. At every
sufficiently late time when the norm is bounded by the same scale,
a fixed amount of mass therefore lies in a band of fixed ratio.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary Escape
open scoped Topology

variable {T a b c r A B γ Ω : ℝ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ} {p q : ℕ → ℝ}

theorem TracePair.packet_at_scale (h : TracePair T u p q) (hu : SmoothSolution u T u₀ u₁)
    (hT : 0 < T) (ha : 0 < a) (hc : 0 < c) (hm : a+c < escapedMass p q (doubledEnergy u 0))
    (hγ : 0 < γ) (hγ' : γ < 1) (hr : 0 < r) (hw : TerminalData (weight γ b) r p q)
    (hΩ : StiffnessRate T u Ω) (hA : 0 < A)
    (hs : Ω/(2*r) < A^(γ-1) * (1/(1-γ):ℝ)^b) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∃ F : Finset ℕ,
      (∀ n ∈ F, A * rate γ b d < freq n ∧ freq n < M u (T-d)/√a) ∧
      c ≤ ∑ n ∈ F, ((freq n * coeff (u (T-d)) n)^2 + coeff (velocity u (T-d)) n^2) := by
  have h₂ : 0 < 2*r := by positivity
  obtain ⟨ω,hω,hω'⟩ := exists_between ((div_lt_iff₀ h₂).mp hs)
  obtain ⟨R,_,hW⟩ := weight_quotient_decreasing hγ' b
  have hlim := (weight_ratio hγ hγ' b hA).eventually_const_lt ((div_lt_iff₀ h₂).mpr hω')
  filter_upwards [h.terminal_packet hu hT ha hc hm hw hΩ hω R,hlim,self_mem_nhdsWithin]
    with d hd hlim' hd'
  obtain ⟨F,hF,hcF⟩ := hd
  refine ⟨F,fun n hn => ⟨?_,(hF n hn).2.1⟩,hcF⟩
  obtain ⟨h₁,_,h₃⟩ := hF n hn
  by_contra! hle
  have hd₀ : 0 < d := hd'
  have hbound := ((lt_div_iff₀ hd₀).mp hlim').le.trans (hW h₁ (h₁.trans hle) hle)
  have hf := freq_pos n
  apply h₃.not_ge
  calc
    _ = 2*r * (ω/(2*r) * d) * freq n := by field_simp
    _ ≤ 2*r * (weight γ b (freq n) / freq n) * freq n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbound h₂.le) hf.le
    _ = _ := by field_simp

/-- Any positive mass strictly below m can be localized on the power-log
scale at every late time with the specified upper estimate. -/
theorem TracePair.terminal_localization (h : TracePair T u p q) (hu : SmoothSolution u T u₀ u₁)
    (hT : 0 < T) (hb : unbounded T u)
    (hγ : 0 < γ) (hγ' : γ < 1) (hr : 0 < r) (hw : TerminalData (weight γ b) r p q) :
    let m := escapedMass p q (doubledEnergy u 0)
    0 < m ∧ ∃ A > 0, ∀ c : ℝ, 0 < c → c < m → ∀ B > 0, ∃ D > 0,
      ∀ᶠ d in 𝓝[>] (0:ℝ), M u (T-d) ≤ B * rate γ b d → ∃ F : Finset ℕ,
        (∀ n ∈ F, A * rate γ b d < freq n ∧ freq n < D * rate γ b d) ∧
        c ≤ ∑ n ∈ F, ((freq n * coeff (u (T-d)) n)^2 + coeff (velocity u (T-d)) n^2) := by
  intro m
  obtain ⟨_,_,_,hm,⟨A,hA,hs⟩,_⟩ := h.terminal_power_log hu hT hb hγ hγ' hr hw
  refine ⟨hm,A,hA,?_⟩
  intro c hc hc' B hB
  obtain ⟨a,ha,ha'⟩ := exists_between (sub_pos.mpr hc')
  have hm' : a+c < escapedMass p q (doubledEnergy u 0) := (lt_sub_iff_add_lt.mp ha')
  refine ⟨B/√a,by positivity,?_⟩
  have hp := h.packet_at_scale hu hT ha hc hm' hγ hγ' hr hw (h.stiffness_rate hu hT) hA hs
  filter_upwards [hp] with d hd hupper
  obtain ⟨F,hF,hcF⟩ := hd
  refine ⟨F,fun n hn => ⟨(hF n hn).1,(hF n hn).2.trans_le ?_⟩,hcF⟩
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hupper (sqrt_nonneg _)

end Kirchhoff.Sharp

#print axioms Kirchhoff.Sharp.TracePair.packet_at_scale
#print axioms Kirchhoff.Sharp.TracePair.terminal_localization
