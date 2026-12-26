module

public import Kirchhoff.Sharp.NecessaryOscillationExact

@[expose] public section

/-!
# Oscillation forced by the initial data alone

The conclusion needs no terminal spectral hypothesis. In particular,
a limit of the stiffness forces the normalized accumulated mass to tend
to infinity for every positive initial power-log radius.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {T γ b r C : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

/-- An arbitrarily late sequence with the critical integral bound
forces a nonzero excursion about every reference stiffness. -/
theorem initial_oscillation (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hb : unbounded T u) (hγ : 0 < γ) (hγ' : γ < 1) (hr : 0 < r)
    (hw : Data (weight γ b) r u₀ u₁)
    (hi : ∃ᶠ y in 𝓝[>] (0:ℝ), I T u y ≤ C * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) y) :
    let X := Flow.physical T u
    ∃ K > 0, (∀ w < K, ∀ᶠ y in 𝓝[>] (0:ℝ),
      I T u y ≤ C * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) y →
      ∃ s ∈ Ioo (T-y) T, ∀ L ∈ Icc 1 X.C,
        w*y < centerDeparture X L (T-y) s) ∧
    (∀ L ≥ 1, ∀ ω < K, ∃ᶠ t in 𝓝[<] T, ω*√L < |X.c t - L|) ∧
    (∀ a b : ℝ, 1 ≤ a → (∀ᶠ t in 𝓝[<] T, a ≤ X.c t ∧ X.c t ≤ b) →
      2*K*√((a+b)/2) ≤ b-a) ∧
    ∀ L : ℝ, ¬ Tendsto X.c (𝓝[<] T) (𝓝 L) := by
  intro X
  obtain ⟨p,q,h⟩ := trace_pair hu hT
  have hR := radius_finite_of_integral hu hT hγ hγ' hr hw hb hi
  let m := 4*radius (weight γ b) u₀ u₁ * (1/(1-γ):ℝ)^b
  have h₀ := sub_pos.mpr hγ'
  have hm : 0 < m := by unfold m; positivity
  have ht : Tendsto (fun x => m*x^(1+γ)) atTop atTop :=
    (tendsto_rpow_atTop (show 0 < 1+γ by positivity)).const_mul_atTop hm
  obtain ⟨A,hA,h₁⟩ := ((eventually_gt_atTop 0).and (ht.eventually (eventually_gt_atTop C))).exists
  obtain ⟨B,hB,h₃⟩ := ((eventually_gt_atTop 0).and
    (ht.eventually (eventually_gt_atTop (C + energyDefect u p q*A^2)))).exists
  have h₂ : C < m*B^(1+γ) :=
    (le_add_of_nonneg_right (mul_nonneg h.defect_nonneg (sq_nonneg A))).trans_lt h₃
  let K := min ((m*A^(1+γ)-C)/(2*A^2)) ((m*B^(1+γ)-C)/(2*B^2))
  have hK : 0 < K := lt_min (div_pos (sub_pos.mpr h₁) (by positivity))
    (div_pos (sub_pos.mpr h₂) (by positivity))
  have hc : ∀ᶠ t in 𝓝[<] T, 1 ≤ X.c t := by
    filter_upwards [Ico_mem_nhdsLT hT] with t ht'
    exact (valid hu hT).lower t ht'
  refine ⟨K,hK,?_,stiffness_oscillation hc hK
    (fun _ hω => h.input_distortion hu hT hb hγ hγ' hR hi hA hB h₃ hω)⟩
  intro w hw'
  have ha : C + 2*w*A^2 < m*A^(1+γ) := by
    have hlt := (lt_div_iff₀ (show 0 < 2*A^2 by positivity)).mp (lt_min_iff.mp hw').1
    linarith only [hlt]
  have hb' : C + 2*w*B^2 < m*B^(1+γ) := by
    have hlt := (lt_div_iff₀ (show 0 < 2*B^2 by positivity)).mp (lt_min_iff.mp hw').2
    linarith only [hlt]
  exact h.critical_mean_oscillation hu hT hb hγ hγ' hR hA hB ha hb' h₃

/-- A convergent stiffness forces unbounded normalized growth even at a
single positive initial radius. -/
theorem stiffness_limit_growth (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hb : unbounded T u) (hγ : 0 < γ) (hγ' : γ < 1) (hr : 0 < r)
    (hw : Data (weight γ b) r u₀ u₁)
    {L : ℝ} (hl : Tendsto (Flow.physical T u).c (𝓝[<] T) (𝓝 L)) :
    (∀ C : ℝ, ∀ᶠ y in 𝓝[>] (0:ℝ),
      C * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) y < I T u y) ∧
    ∀ B : ℝ, ∃ᶠ y in 𝓝[>] (0:ℝ), B * rate γ b y < M u (T-y) := by
  have hi (C : ℝ) : ∀ᶠ y in 𝓝[>] (0:ℝ),
      C * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) y < I T u y := by
    by_contra hh
    have hf := (not_eventually.mp hh).mono fun _ ht => le_of_not_gt ht
    obtain ⟨_,_,_,_,_,hn⟩ := initial_oscillation hu hT hb hγ hγ' hr hw hf
    exact hn L hl
  refine ⟨hi,?_⟩
  intro B
  by_contra hh
  have hm := (not_frequently.mp hh).mono fun _ ht => le_of_not_gt ht
  rw [← rate_profile_eq hγ' b] at hm
  have h₀ := sub_pos.mpr hγ'
  have hk : 0 < (1+γ)/(1-γ) := by positivity
  obtain ⟨C,hC⟩ := exists_gt (B^2/((1+γ)/(1-γ)))
  obtain ⟨_,hlarge,hsmall⟩ := ((hi C).and
    (mass_integral_upper (valid hu hT) hk hm hC)).exists
  exact hlarge.not_ge hsmall

#print axioms initial_oscillation
#print axioms stiffness_limit_growth

end Kirchhoff.Sharp
