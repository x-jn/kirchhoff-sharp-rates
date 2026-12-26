module

public import Kirchhoff.Sharp.WeakTraceMeanBarrier
public import Kirchhoff.Sharp.WeakTraceVirialMean

@[expose] public section

/-!
# Terminal growth with the improved virial constant

For an arbitrary weight with decreasing quotient the instantaneous
comparison uses the virial slope. For a power-logarithmic weight the
same improvement holds simultaneously for all positive moments,
the accumulated mass and a finite spectral packet.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary Escape
open scoped Topology

variable {T a b c A B γ r τ ω R : ℝ} {φ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
  {u₀ u₁ : ℝ → ℝ} {p q : ℕ → ℝ}

theorem TracePair.virial_clock (h : TracePair T u p q) (hu : SmoothSolution u T u₀ u₁)
    (hT : 0 < T) (ha : 0 < a) (hm : a < escapedMass p q (doubledEnergy u 0))
    (hr : 0 < r) (hw : TerminalData φ r p q) (hW : AntitoneOn (fun x => φ x / x) (Ici R))
    (hω : virialSlope (terminalStiffness p) (escapedMass p q (doubledEnergy u 0)) < ω) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), 2*r*(φ (M u (T-d)/√a) / (M u (T-d)/√a)) < ω*d := by
  filter_upwards [h.terminal_mean_clock hu hT ha hm hr hw hW,
    (h.virial_mean_rate hu hT).2 ω hω] with d hd hcmp
  obtain ⟨L,hL,hbound⟩ := hcmp
  obtain ⟨s,hs,hl⟩ := hd.exists
  exact (hl L hL).trans_le (hbound s hs)

theorem TracePair.virial_power_log (h : TracePair T u p q) (hu : SmoothSolution u T u₀ u₁)
    (hT : 0 < T) (hb : unbounded T u) (hγ : 0 < γ) (hγ' : γ < 1)
    (hr : 0 < r) (hw : TerminalData (weight γ b) r p q) :
    let X := Flow.physical T u
    let m := escapedMass p q (doubledEnergy u 0)
    let Ω := virialSlope (terminalStiffness p) m
    0 < m ∧ Ω < terminalSlope p q (doubledEnergy u 0) ∧
    ∀ a c : ℝ, 0 < a → 0 < c → a+c < m → ∀ A > 0, Ω/(2*r) < A^(γ-1)*(1/(1-γ):ℝ)^b →
      ∀ τ : ℝ, τ < c*A^2 / ((1+γ)/(1-γ)) →
      ∀ᶠ d in 𝓝[>] (0:ℝ),
        (∃ F : Finset ℕ, (∀ n ∈ F, A*rate γ b d < freq n ∧ freq n < M u (T-d)/√a) ∧
          c ≤ ∑ n ∈ F, X.e n (T-d)) ∧
        √c * (A*rate γ b d) ≤ M u (T-d) ∧
        (∀ σ : ℝ, 0 < σ → c * (A*rate γ b d)^(4*σ) ≤ Z σ u (T-d)) ∧
        τ * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) d ≤ I T u d := by
  intro X m Ω
  have hg := h.defect_of_critical hu hT hb (hw.critical_power_log hγ hr)
  have hm : 0 < m := escapedMass_pos hg
  have ha : 0 < terminalStiffness p := zero_lt_one.trans_le (terminalStiffness_ge p)
  refine ⟨hm,virialSlope_lt ha hm,?_⟩
  intro d c hd hc hdc A hA hs τ hτ
  exact h.mean_power_log hu hT hd hc hdc hγ hγ' hr hw (h.virial_mean_rate hu hT) hA hs hτ

/-- A strict multiplicative improvement of the quantitative defect
constraint at the terminal radius. -/
theorem terminal_virial_gap {f g : ℝ → ℝ}
    (h : TracePair T u (fun n => freq n * coeff f n) (coeff g))
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (hb : unbounded T u)
    (hγ : 0 < γ) (hγ' : γ < 1) (hr : 0 < r) (hw : Data (weight γ b) r f g)
    (hB : 0 < B) (hupper :
      (∃ᶠ d in 𝓝[>] (0:ℝ), M u (T-d) ≤ B * rate γ b d) ∨
      (∃ᶠ d in 𝓝[>] (0:ℝ), I T u d ≤
        (B^2 / ((1+γ)/(1-γ))) * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) d)) :
    let p := fun n => freq n * coeff f n
    let q := coeff g
    let E := doubledEnergy u 0
    let L := terminalCenter p q E
    let m := escapedMass p q E
    let Ω := virialSlope (terminalStiffness p) m
    let D := (m/(2*√L))/Ω
    let Δ := E - phaseEnergy 1 p q
    let ρ := radius (weight γ b) f g
    let P := 1/(1-γ)
    1 < D ∧ 0 < ρ ∧ 4*(D*ρ)*P^b*L^(1+γ/2) ≤ B^(1-γ) * Δ^((1+γ)/2) ∧
      (4*(D*ρ)*P^b / B^(1-γ))^(2/(1+γ)) ≤ Δ := by
  intro p q E L m Ω D Δ ρ P
  have ht := terminal_radius_of_upper h hu hT hb hγ hγ' hr hw hB hupper
  have hρ : 0 < ρ := hr.trans_le ht.2.1
  have hg := h.defect_of_critical hu hT hb ((terminalData_iff.mpr hw).critical_power_log hγ hr)
  have hm : 0 < m := escapedMass_pos hg
  have hP : 0 < P^b := Real.rpow_pos_of_pos (one_div_pos.mpr (sub_pos.mpr hγ')) b
  have hv := terminal_virial_inequality h hu hT hb hγ hγ' hr hw hB hupper
  have hΩ : 0 < Ω := hv.1.trans_le hv.2.1
  have hD : 1 < D := (one_lt_div hΩ).mpr hv.2.2
  have hD' := zero_lt_one.trans hD
  have he : D * Ω = m/(2*√L) := div_mul_cancel₀ _ hΩ.ne'
  have hK : 2*ρ*(B/√m)^(γ-1)*P^b ≤ Ω := hv.2.1
  have hw' : D*ρ ≤ (m/(2*√L))/(2*((B/√m)^(γ-1)*P^b)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [he,mul_le_mul_of_nonneg_left hK hD'.le]
  have hgap := slope_radius_balance hγ hB hm (terminalCenter_ge h.bound)
    hP (mul_pos hD' hρ).le hw'
  have he' : m*L = Δ := mass_mul_center h.bound
  change _ ≤ _ * (m*L)^((1+γ)/2) ∧ _ ≤ m*L at hgap
  rw [he'] at hgap
  exact ⟨hD,hρ,hgap⟩

end Kirchhoff.Sharp

#print axioms Kirchhoff.Sharp.TracePair.virial_clock
#print axioms Kirchhoff.Sharp.TracePair.virial_power_log
#print axioms Kirchhoff.Sharp.terminal_virial_gap
