module

public import Kirchhoff.Sharp.NecessaryDistortionRadius
public import Kirchhoff.Sharp.NecessaryOscillationConverse

@[expose] public section

/-!
# Mean distortion, the trace defect and the radius loss

The asymptotic stiffness window at the trace supplies a concrete
mean distortion bound. Conversely a critical integral upper bound
along a sequence forces a positive mean distortion, quantitatively
in the exact initial radius.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {T γ b A B C ω : ℝ} {p q : ℕ → ℝ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ f g : ℝ → ℝ}

theorem StiffnessRate.mean (hω : StiffnessRate T u ω) (hu : SmoothSolution u T u₀ u₁)
    (hT : 0 < T) : MeanStiffnessRate T u ω := by
  refine ⟨hω.1,fun ν hν => ?_⟩
  obtain ⟨L,hL,hc⟩ := hω.departure hu hT hν
  exact hc.mono fun _ hh => ⟨L,hL,hh⟩

theorem TracePair.mean_rate (h : TracePair T u p q) (hu : SmoothSolution u T u₀ u₁)
    (hT : 0 < T) : MeanStiffnessRate T u (terminalSlope p q (doubledEnergy u 0)) :=
  (h.stiffness_rate hu hT).mean hu hT

/-- Lower bound on every mean distortion rate, including the
one prescribed by the terminal energy defect. -/
theorem TracePair.input_mean_lower (h : TracePair T u p q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (hb : unbounded T u)
    (hγ : 0 < γ) (hγ' : γ < 1) (hr : 0 < radius (weight γ b) u₀ u₁)
    (hi : ∃ᶠ y in 𝓝[>] (0:ℝ), I T u y ≤ C * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) y)
    (hA : 0 < A) (hB : 0 < B)
    (h₃ : C + energyDefect u p q*A^2 <
      4*radius (weight γ b) u₀ u₁ * (1/(1-γ):ℝ)^b * B^(1+γ))
    (hω : MeanStiffnessRate T u ω) :
    let m := 4*radius (weight γ b) u₀ u₁ * (1/(1-γ):ℝ)^b
    min ((m*A^(1+γ)-C)/(2*A^2)) ((m*B^(1+γ)-C)/(2*B^2)) ≤ ω := by
  intro m
  by_contra! hsmall
  obtain ⟨w,hw,hw'⟩ := exists_between hsmall
  have ha : C + 2*w*A^2 < m*A^(1+γ) := by
    have hlt := (lt_div_iff₀ (show 0 < 2*A^2 by positivity)).mp (lt_min_iff.mp hw').1
    linarith only [hlt]
  have hb' : C + 2*w*B^2 < m*B^(1+γ) := by
    have hlt := (lt_div_iff₀ (show 0 < 2*B^2 by positivity)).mp (lt_min_iff.mp hw').2
    linarith only [hlt]
  have hm := h.critical_mean_oscillation hu hT hb hγ hγ' hr hA hB ha hb' h₃
  obtain ⟨y,hy,hm',L,hL,hc'⟩ := (hi.and_eventually (hm.and (hω.2 w hw))).exists
  obtain ⟨s,hs,hlarge⟩ := hm' hy
  exact (hlarge L hL).not_ge (hc' s hs)

theorem TracePair.input_defect_lower (h : TracePair T u p q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (hb : unbounded T u)
    (hγ : 0 < γ) (hγ' : γ < 1) (hr : 0 < radius (weight γ b) u₀ u₁)
    (hi : ∃ᶠ y in 𝓝[>] (0:ℝ), I T u y ≤ C * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) y)
    (hA : 0 < A) (hB : 0 < B)
    (h₃ : C + energyDefect u p q*A^2 <
      4*radius (weight γ b) u₀ u₁ * (1/(1-γ):ℝ)^b * B^(1+γ)) :
    let m := 4*radius (weight γ b) u₀ u₁ * (1/(1-γ):ℝ)^b
    let K := min ((m*A^(1+γ)-C)/(2*A^2)) ((m*B^(1+γ)-C)/(2*B^2))
    let L := terminalCenter p q (doubledEnergy u 0)
    2*K*L*√L ≤ energyDefect u p q := by
  intro m K L
  have hs : K ≤ terminalSlope p q (doubledEnergy u 0) :=
    h.input_distortion hu hT hb hγ hγ' hr hi hA hB h₃ (h.stiffness_rate hu hT)
  have hl : 0 < L := zero_lt_one.trans_le (terminalCenter_ge h.bound)
  have hm : K * (2 * √L) ≤ escapedMass p q (doubledEnergy u 0) :=
    (le_div_iff₀ (show 0 < 2 * √L by positivity)).mp hs
  rw [energyDefect,← mass_mul_center h.bound]
  change 2*K*L*√L ≤ escapedMass p q (doubledEnergy u 0) * L
  linarith only [mul_le_mul_of_nonneg_right hm hl.le]

theorem TracePair.radius_transfer_center
    (h : TracePair T u (fun n => freq n * coeff f n) (coeff g))
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (hb : unbounded T u)
    (hγ : 0 < γ) (hγ' : γ < 1) (hA : 0 < A) (hC : 0 < C)
    (hi : ∀ᶠ y in 𝓝[>] (0:ℝ), I T u y ≤ C * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) y) :
    BddAbove (radii (weight γ b) u₀ u₁) ∧ BddAbove (radii (weight γ b) f g) ∧
      |radius (weight γ b) u₀ u₁ - radius (weight γ b) f g| ≤
        meanLoss (terminalSlope (fun n => freq n * coeff f n) (coeff g) (doubledEnergy u 0)) γ b C A := by
  exact h.radius_transfer_mean hu hT hb (h.mean_rate hu hT) hγ hγ' hA hC hi

theorem TracePair.radius_transfer_center_of_mass
    (h : TracePair T u (fun n => freq n * coeff f n) (coeff g))
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (hb : unbounded T u)
    (hγ : 0 < γ) (hγ' : γ < 1) (hA : 0 < A)
    (hm : ∀ᶠ y in 𝓝[>] (0:ℝ), M u (T-y) ≤ B * rate γ b y) :
    BddAbove (radii (weight γ b) u₀ u₁) ∧ BddAbove (radii (weight γ b) f g) ∧
      |radius (weight γ b) u₀ u₁ - radius (weight γ b) f g| ≤
        meanLoss (terminalSlope (fun n => freq n * coeff f n) (coeff g) (doubledEnergy u 0)) γ b
          (B^2/((1+γ)/(1-γ))) A := by
  exact h.radius_transfer_mean_of_mass hu hT hb (h.mean_rate hu hT) hγ hγ' hA hm

#print axioms StiffnessRate.mean
#print axioms TracePair.mean_rate
#print axioms TracePair.input_mean_lower
#print axioms TracePair.input_defect_lower
#print axioms TracePair.radius_transfer_center
#print axioms TracePair.radius_transfer_center_of_mass

end Kirchhoff.Sharp
