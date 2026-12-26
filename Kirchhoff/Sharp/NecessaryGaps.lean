module

public import Kirchhoff.Sharp.NecessaryDensity

@[expose] public section

/-!
# Obstructions from large gaps in the initial data

The obstruction applies even if the intermediate modes are present,
provided that their initial energies are sufficiently small.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {T γ b r : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

theorem small_bands_force_growth (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hb : unbounded T u) (hγ : 0 < γ) (hγ' : γ < 1) (hr : 0 < r)
    (hw : Data (weight γ b) r u₀ u₁)
    (hg : ∀ K > 2*r, ∃ᶠ x in atTop, ∀ n, x ≤ freq n → freq n < K/(2*r)*x →
      inputEnergy u₀ u₁ n ≤ exp (-(K*weight γ b x))) :
    (∀ C : ℝ, ∃ᶠ y in 𝓝[>] (0:ℝ),
      C * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) y < I T u y) ∧
    (∀ C : ℝ, ∃ᶠ y in 𝓝[>] (0:ℝ), C * rate γ b y < M u (T-y)) := by
  have hI (C : ℝ) : ∃ᶠ y in 𝓝[>] (0:ℝ),
      C * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) y < I T u y := by
    by_contra hn
    have hi := (not_frequently.mp hn).mono fun _ hx => not_lt.mp hx
    obtain ⟨K,hK,hk⟩ := input_density_of_integral hu hT hb hγ hγ' hr hw hi
    obtain ⟨x,hx,n,hn,hn',he,_⟩ := ((hg K hK).and_eventually hk).exists
    exact he.not_ge (hx n hn hn')
  refine ⟨hI,?_⟩
  intro C
  by_contra hn
  have hm := (not_frequently.mp hn).mono fun _ hx => not_lt.mp hx
  obtain ⟨K,hK,hk⟩ := input_density_of_mass hu hT hb hγ hγ' hr hw hm
  obtain ⟨x,hx,n,hn,hn',he,_⟩ := ((hg K hK).and_eventually hk).exists
  exact he.not_ge (hx n hn hn')

theorem gaps_force_growth (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hb : unbounded T u) (hγ : 0 < γ) (hγ' : γ < 1) (hr : 0 < r)
    (hw : Data (weight γ b) r u₀ u₁)
    (hg : ∀ A > (1:ℝ), ∃ᶠ x in atTop, ∀ n, x ≤ freq n → freq n < A*x →
      inputEnergy u₀ u₁ n = 0) :
    (∀ C : ℝ, ∃ᶠ y in 𝓝[>] (0:ℝ),
      C * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) y < I T u y) ∧
    (∀ C : ℝ, ∃ᶠ y in 𝓝[>] (0:ℝ), C * rate γ b y < M u (T-y)) := by
  apply small_bands_force_growth hu hT hb hγ hγ' hr hw
  intro K hK
  refine (hg (K/(2*r)) ((one_lt_div (by positivity)).mpr hK)).mono ?_
  intro x hx n hn hn'
  exact (hx n hn hn').trans_le (exp_pos _).le

#print axioms small_bands_force_growth
#print axioms gaps_force_growth

end Kirchhoff.Sharp
