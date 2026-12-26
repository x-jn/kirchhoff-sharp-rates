module

public import Kirchhoff.Sharp.NecessaryVirialSlope

@[expose] public section

/-!
# Optimizing the reference stiffness by the virial constraint

Let a be the stiffness of the terminal displacement and m the largest
possible strain excess compatible with the energy loss. The mean
constraint favors the upper endpoint a+m as a comparison stiffness.
A mixture supported on the two endpoints certifies optimality among
probability laws on this interval constrained by that one moment.
This algebraic assertion does not claim that a solution has such a law.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary Virial
open scoped Topology

variable {T a m L c δ Δ : ℝ} {p q : ℕ → ℝ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

def virialSlope (a m : ℝ) := m*√(a+m)/(2*a+3*m/2)

/-- The mean estimate is strictly better than the midpoint bound as
soon as the defect is positive. -/
theorem virialSlope_lt (ha : 0 < a) (hm : 0 < m) :
    virialSlope a m < m/(2*√(a+m/2)) := by
  have hs : √(a+m)*(2*√(a+m/2)) < 2*a+3*m/2 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow,sq_sqrt (by positivity),mul_pow,sq_sqrt (by positivity)]
    linarith only [sq_pos_of_pos hm]
  rw [virialSlope,div_lt_div_iff₀ (by positivity) (by positivity),mul_assoc]
  exact mul_lt_mul_of_pos_left hs hm

/-- The two endpoint weights are a+m and a+m/2 before normalization. -/
theorem virial_mixture (ha : 0 < a) (hm : 0 ≤ m) (hΔ : Δ = m*(a+m/2)) :
    (a+m)*residual a Δ a + (a+m/2)*residual a Δ (a+m) = 0 ∧
    ∀ L : ℝ, 0 < L → virialSlope a m ≤
      ((a+m)*|a-L|+(a+m/2)*|a+m-L|) / ((2*a+3*m/2)*√L) := by
  refine ⟨by rw [hΔ]; unfold Virial.residual; ring,?_⟩
  intro L hL
  have h₁ := mul_le_mul_of_nonneg_left (neg_le_abs (a-L)) (show 0 ≤ a+m by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (le_abs_self (a+m-L)) (show 0 ≤ a+m/2 by positivity)
  have hs : 0 ≤ a+m+L-2*√(a+m)*√L := by
    linarith only [sq_nonneg (√(a+m)-√L),sq_sqrt (by positivity : 0 ≤ a+m),sq_sqrt hL.le]
  have hv : m*√(a+m)*√L ≤ (a+m)*|a-L|+(a+m/2)*|a+m-L| := by
    linarith only [h₁,h₂,mul_nonneg hm hs]
  rw [virialSlope,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hv (show 0 ≤ 2*a+3*m/2 by positivity)]

/-- An affine majorant in the signed virial residual. The error is
uniform on a slightly enlarged stiffness interval. -/
theorem Virial.envelope (ha : 0 < a) (hm : 0 ≤ m) (hΔ : Δ = m*(a+m/2))
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hc : a-δ ≤ c ∧ c ≤ a+m+δ) :
    (2*a+3*m/2)*√(a+m)*(|c-(a+m)|/√(a+m)) ≤
      m*(a+m)+(4*a+9*m/2+3/2)*δ+residual a Δ c := by
  have hx := mul_nonneg (sub_nonneg.mpr hc.1) (sub_nonneg.mpr hc.2)
  have hab : |c-(a+m)| ≤ (a+m)-c+2*δ := by
    rw [abs_le]
    constructor <;> linarith only [hδ,hc.2]
  have hw := mul_le_mul_of_nonneg_left hab (show 0 ≤ 2*a+3*m/2 by positivity)
  rw [show (2*a+3*m/2)*√(a+m)*(|c-(a+m)|/√(a+m)) =
    (2*a+3*m/2)*|c-(a+m)| by field_simp]
  unfold Virial.residual
  linarith only [hΔ,hw,hx,mul_le_of_le_one_right hδ hδ']

theorem TracePair.virial_center (h : TracePair T u p q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) :
    terminalStiffness p + escapedMass p q (doubledEnergy u 0) ∈ Icc 1 (Flow.physical T u).C := by
  let X := Flow.physical T u
  let a := terminalStiffness p
  let m := escapedMass p q (doubledEnergy u 0)
  have hm : 0 ≤ m := escapedMass_nonneg h.bound
  have hC : 0 < X.C := zero_lt_one.trans_le (valid hu hT).C_ge
  have he : m*(a+m/2) = X.E-Escape.phaseEnergy 1 p q := mass_mul_center h.bound
  refine ⟨(terminalStiffness_ge p).trans (le_add_of_nonneg_right hm),?_⟩
  apply le_of_sq_le_sq _ hC.le
  have hp : 0 < 1 + 2*X.E := sqrt_pos.mp hC
  change (a+m)^2 ≤ X.C^2
  rw [Flow.C,sq_sqrt hp.le]
  have hq : 0 ≤ ∑' n, q n^2 := tsum_nonneg fun _ => sq_nonneg _
  unfold Escape.phaseEnergy a terminalStiffness at he
  unfold a terminalStiffness
  linarith only [he,hq]

theorem TracePair.virial_envelope (h : TracePair T u p q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) :
    let X := Flow.physical T u
    let a := terminalStiffness p
    let m := escapedMass p q (doubledEnergy u 0)
    ∀ᶠ t in 𝓝[<] T, (2*a+3*m/2)*√(a+m)*(|X.c t-(a+m)|/√(a+m)) ≤
      m*(a+m)+ε+residual a (energyDefect u p q) (X.c t) := by
  intro X a m
  have ha : 0 < a := zero_lt_one.trans_le (terminalStiffness_ge p)
  have hm : 0 ≤ m := escapedMass_nonneg h.bound
  have hΔ : energyDefect u p q = m*(a+m/2) := (mass_mul_center h.bound).symm
  let B := 4*a+9*m/2+3/2
  have hB : 0 < B := by unfold B; positivity
  let δ := min 1 (ε/B)
  have hδ : 0 < δ := lt_min one_pos (div_pos hε hB)
  have he : B*δ ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ hB).mp (min_le_right _ _)
  filter_upwards [h.stiffness_window hu hT hδ] with t ht
  exact (Virial.envelope ha hm hΔ hδ.le (min_le_left ..) ht).trans
    (add_le_add (add_le_add le_rfl he) le_rfl)

end Kirchhoff.Sharp

#print axioms Kirchhoff.Sharp.virialSlope_lt
#print axioms Kirchhoff.Sharp.virial_mixture
#print axioms Kirchhoff.Sharp.Virial.envelope
#print axioms Kirchhoff.Sharp.TracePair.virial_center
#print axioms Kirchhoff.Sharp.TracePair.virial_envelope
