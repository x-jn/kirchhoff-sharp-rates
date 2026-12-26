module

public import Kirchhoff.Sharp.WeakTraceTerminal
public import Kirchhoff.Sharp.WeakTraceBalance
public import Kirchhoff.Sharp.WeakTraceVariation

@[expose] public section

/-!
# Terminal radius, energy loss and persistent stiffness oscillations

A single sequence with controlled mass or controlled accumulated mass gives
both estimates. The actual supremum of admitted terminal radii enters the
bounds, even when the series diverges there. Initial spectral information is
unnecessary.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary Escape
open scoped Topology

variable {T γ b r B : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ f g : ℝ → ℝ}
variable (h : TracePair T u (fun n => freq n * coeff f n) (coeff g))
  (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (hb : unbounded T u)
  (hγ : 0 < γ) (hγ' : γ < 1) (hr : 0 < r) (hw : Data (weight γ b) r f g)
  (hB : 0 < B) (hupper :
    (∃ᶠ d in 𝓝[>] (0:ℝ), M u (T-d) ≤ B * rate γ b d) ∨
    (∃ᶠ d in 𝓝[>] (0:ℝ), I T u d ≤
      (B^2 / ((1+γ)/(1-γ))) * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) d))

include h hu hT hb hγ hγ' hr hw hB hupper

theorem terminal_gap_lower :
    let p := fun n => freq n * coeff f n
    let q := coeff g
    let E := doubledEnergy u 0
    let L := terminalCenter p q E
    let Δ := E - phaseEnergy 1 p q
    let ρ := radius (weight γ b) f g
    let P := 1/(1-γ)
    0 < ρ ∧ 4*ρ*P^b*L^(1+γ/2) ≤ B^(1-γ) * Δ^((1+γ)/2) ∧
      (4*ρ*P^b / B^(1-γ))^(2/(1+γ)) ≤ Δ := by
  intro p q E L Δ ρ P
  have ht := terminal_radius_of_upper h hu hT hb hγ hγ' hr hw hB hupper
  have hρ : 0 < ρ := hr.trans_le ht.2.1
  have hg := h.defect_of_critical hu hT hb ((terminalData_iff.mpr hw).critical_power_log hγ hr)
  have hP : 0 < P^b := Real.rpow_pos_of_pos (one_div_pos.mpr (sub_pos.mpr hγ')) b
  have hgap := slope_radius_balance hγ hB (escapedMass_pos hg) (terminalCenter_ge h.bound)
    hP hρ.le ht.2.2.1
  rw [mass_mul_center h.bound] at hgap
  exact ⟨hρ,hgap⟩

theorem terminal_oscillation :
    let p := fun n => freq n * coeff f n
    let q := coeff g
    let m := escapedMass p q (doubledEnergy u 0)
    let ρ := radius (weight γ b) f g
    let K := 2*ρ*(B/√m)^(γ-1)*(1/(1-γ):ℝ)^b
    let c := (Flow.physical T u).c
    0 < K ∧
    (∀ L ≥ 1, ∀ ω < K, ∃ᶠ t in 𝓝[<] T, ω*√L < |c t - L|) ∧
    (∀ a b : ℝ, 1 ≤ a → (∀ᶠ t in 𝓝[<] T, a ≤ c t ∧ c t ≤ b) →
      2*K*√((a+b)/2) ≤ b-a) ∧
    ∀ L : ℝ, ¬ Tendsto c (𝓝[<] T) (𝓝 L) := by
  intro p q m ρ K c
  have ht := terminal_radius_of_upper h hu hT hb hγ hγ' hr hw hB hupper
  have hρ : 0 < ρ := hr.trans_le ht.2.1
  have hg := h.defect_of_critical hu hT hb ((terminalData_iff.mpr hw).critical_power_log hγ hr)
  have hm : 0 < m := escapedMass_pos hg
  have hp := sub_pos.mpr hγ'
  have hK : 0 < K := by unfold K; positivity
  have hc : ∀ᶠ t in 𝓝[<] T, 1 ≤ c t := by
    filter_upwards [Ico_mem_nhdsLT hT] with t ht'
    exact (valid hu hT).lower _ ht'
  refine ⟨hK,stiffness_oscillation hc hK ?_⟩
  intro ω hω
  have ha := terminal_radius_of_upper_at h hu hT hb hω hγ hγ' hr hw hB hupper
  have hd : 0 < 2*((B/√m)^(γ-1)*(1/(1-γ):ℝ)^b) := by positivity
  have hineq : ρ * (2*((B/√m)^(γ-1)*(1/(1-γ):ℝ)^b)) ≤ ω :=
    (le_div_iff₀ hd).mp ha.2.2.1
  unfold K
  linarith only [hineq]

end Kirchhoff.Sharp

#print axioms Kirchhoff.Sharp.terminal_gap_lower
#print axioms Kirchhoff.Sharp.terminal_oscillation
