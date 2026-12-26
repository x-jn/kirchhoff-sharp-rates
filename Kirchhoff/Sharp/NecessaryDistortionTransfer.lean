module

public import Kirchhoff.Sharp.NecessaryDistortionScale

@[expose] public section

/-!
# Summability transfer with scale-dependent reference stiffness

For each choice of cutoff multiplier, transfer in either direction
holds with any loss strictly above a computable threshold. The
threshold itself is used only in comparisons of suprema.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {T γ b A C B r s c ω : ℝ} {p q a d : ℕ → ℝ} {φ : ℝ → ℝ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

private theorem mean_transfer_sum (ha : ∀ n, 0 ≤ a n)
    (h : ∀ᶠ n in atTop, a n ≤ c * d n * exp (2*(r-s)*φ (freq n)))
    (hw : Summable (fun n => exp (2*r*φ (freq n)) * d n)) :
    Summable (fun n => exp (2*s*φ (freq n)) * a n) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  apply (summable_nat_add_iff N).mp
  refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (exp_pos _).le (ha _)) (fun n => ?_)
    ((summable_nat_add_iff N).mpr (hw.mul_left c))
  apply (mul_le_mul_of_nonneg_left (hN (n+N) (Nat.le_add_left ..)) (exp_pos _).le).trans_eq
  calc
    _ = c * ((exp (2*s*φ (freq (n+N))) * exp (2*(r-s)*φ (freq (n+N)))) * d (n+N)) := by ring
    _ = _ := by rw [← exp_add,show 2*s*φ (freq (n+N)) + 2*(r-s)*φ (freq (n+N)) =
      2*r*φ (freq (n+N)) by ring]

theorem TracePair.transfer_mean (h : TracePair T u p q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (hb : unbounded T u)
    (hω : MeanStiffnessRate T u ω)
    (hγ : 0 < γ) (hγ' : γ < 1) (hA : 0 < A) (hC : 0 < C)
    (hi : ∀ᶠ y in 𝓝[>] (0:ℝ), I T u y ≤ C * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) y)
    (hL : meanLoss ω γ b C A < r-s) :
    (Data (weight γ b) r u₀ u₁ → TerminalData (weight γ b) s p q) ∧
    (TerminalData (weight γ b) r p q → Data (weight γ b) s u₀ u₁) := by
  have hm := h.mode_transfer_mean hu hT hb hω hγ hγ' hA hC hi hL
  constructor
  · intro hw
    exact mean_transfer_sum (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
      (hm.mono fun _ hh => hh.1) hw
  · intro hw
    have hn (n : ℕ) : 0 ≤ inputEnergy u₀ u₁ n := by unfold inputEnergy; positivity
    exact mean_transfer_sum hn (hm.mono fun _ hh => hh.2) hw

theorem TracePair.transfer_mean_of_mass (h : TracePair T u p q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (hb : unbounded T u)
    (hω : MeanStiffnessRate T u ω)
    (hγ : 0 < γ) (hγ' : γ < 1) (hA : 0 < A)
    (hm : ∀ᶠ y in 𝓝[>] (0:ℝ), M u (T-y) ≤ B * rate γ b y)
    (hL : meanLoss ω γ b (B^2/((1+γ)/(1-γ))) A < r-s) :
    (Data (weight γ b) r u₀ u₁ → TerminalData (weight γ b) s p q) ∧
    (TerminalData (weight γ b) r p q → Data (weight γ b) s u₀ u₁) := by
  have h₀ := sub_pos.mpr hγ'
  have hk : 0 < (1+γ)/(1-γ) := by positivity
  let L := 2*(r-s)*A^2 * (A^(γ-1)*(1/(1-γ):ℝ)^b)
  let R := ω*A^2
  have hL' : B^2/((1+γ)/(1-γ))/2 + R < L := (meanLoss_lt hγ' hA).mp hL
  obtain ⟨C,hC,hC'⟩ := exists_between
    (show B^2/((1+γ)/(1-γ)) < 2*(L-R) by linarith only [hL'])
  have hc := (div_nonneg (sq_nonneg B) hk.le).trans_lt hC
  rw [← rate_profile_eq hγ' b] at hm
  apply h.transfer_mean hu hT hb hω hγ hγ' hA hc (mass_integral_upper (valid hu hT) hk hm hC)
  apply (meanLoss_lt hγ' hA).mpr
  change C/2 + R < L
  linarith only [hC']

#print axioms TracePair.transfer_mean
#print axioms TracePair.transfer_mean_of_mass

end Kirchhoff.Sharp
