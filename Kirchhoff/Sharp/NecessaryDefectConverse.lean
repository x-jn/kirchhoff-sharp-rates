module

public import Kirchhoff.Sharp.NecessaryDefectExact
public import Kirchhoff.Sharp.WeakTraceGraph

@[expose] public section

/-!
# A growth criterion forcing energy loss and full-time escape

A bound on the normalized integral along some sequence suffices. This
is weaker than an eventual bound on the normalized mass. The conclusion
at the exact radius involves the actual deficit, without an auxiliary
energy parameter.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {T γ b r C : ℝ} {p q : ℕ → ℝ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

private theorem compare_integral {c k w : ℝ}
    (hi : ∃ᶠ y in 𝓝[>] (0:ℝ), I T u y ≤ C * profileTime k w y)
    (hl : ∀ᶠ y in 𝓝[>] (0:ℝ), c * profileTime k w y ≤ I T u y) :
    c ≤ C := by
  obtain ⟨y,hy,hl',hy'⟩ := (hi.and_eventually (hl.and
    (eventually_mem_set.mpr (Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1))))).exists
  exact (mul_le_mul_iff_of_pos_right (profileTime_pos k w hy'.1 hy'.2)).mp (hl'.trans hy)

theorem radius_finite_of_integral (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hγ : 0 < γ) (hγ' : γ < 1) (hr : 0 < r) (hw : Data (weight γ b) r u₀ u₁)
    (hb : unbounded T u)
    (hi : ∃ᶠ y in 𝓝[>] (0:ℝ), I T u y ≤ C * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) y) :
    0 < radius (weight γ b) u₀ u₁ := by
  have hp : ¬ ∀ x > 0, Data (weight γ b) x u₀ u₁ := by
    intro hall
    have hh := (every_radius_growth hu hT hγ hγ' hall hb).1 (C+1)
    exact (lt_add_one C).not_ge (compare_integral hi hh)
  push Not at hp
  obtain ⟨R,_,hn⟩ := hp
  exact (Threshold.of_failure hr hw hn
    (Eventually.of_forall fun n => (weight_pos (freq_pos n) γ b).le)).radius_pos hr

/-- The matching integral bound can hold on only a subsequence.
It still forces a positive energy defect and constrains its size. -/
theorem TracePair.defect_of_integral (h : TracePair T u p q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hγ : 0 < γ) (hγ' : γ < 1) (hr : 0 < r) (hw : Data (weight γ b) r u₀ u₁)
    (hb : unbounded T u)
    (hi : ∃ᶠ y in 𝓝[>] (0:ℝ), I T u y ≤ C * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) y) :
    0 < energyDefect u p q ∧
    radiusThreshold (energyDefect u p q) γ b (radius (weight γ b) u₀ u₁) ≤ C := by
  have hd : 0 < energyDefect u p q := by
    refine lt_of_le_of_ne h.defect_nonneg (fun he => ?_)
    have hh := (h.full_energy_growth he.symm hu hT hγ hγ' hr hw hb).1 (C+1)
    exact (lt_add_one C).not_ge (compare_integral hi hh)
  have hR := radius_finite_of_integral hu hT hγ hγ' hr hw hb hi
  refine ⟨hd,?_⟩
  by_contra! hc
  obtain ⟨c,hc₀,hc₁⟩ := exists_between hc
  exact hc₀.not_ge (compare_integral hi ((h.critical_rates hd hu hT hγ hγ' hR hb).2.1 c hc₁))

/-- The upper bound on the normalized integral and one admitted radius
force full-time divergence of every positive spectral moment, and a
strict quantitative deficit at the weak terminal state. -/
theorem critical_integral_escape (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hγ : 0 < γ) (hγ' : γ < 1) (hr : 0 < r) (hw : Data (weight γ b) r u₀ u₁)
    (hb : unbounded T u)
    (hi : ∃ᶠ y in 𝓝[>] (0:ℝ), I T u y ≤ C * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) y) :
    0 < radius (weight γ b) u₀ u₁ ∧ NoStrongTrace u T ∧
    (∀ σ : ℝ, 0 < σ →
      Tendsto (fun t => normSq (1 / 2 + σ) (u t) + normSq σ (velocity u t)) (𝓝[<] T) atTop) ∧
    ∃ p q, TracePair T u p q ∧ 0 < energyDefect u p q ∧
      energyDefect u p q < doubledEnergy u 0 ∧
      radiusThreshold (energyDefect u p q) γ b (radius (weight γ b) u₀ u₁) ≤ C := by
  obtain ⟨p,q,h⟩ := trace_pair hu hT
  obtain ⟨hd,hc⟩ := h.defect_of_integral hu hT hγ hγ' hr hw hb hi
  have hpos := (h.positive_iff hu hT).mpr ((valid hu hT).E_pos hb)
  have hgraph : graphEnergy h.state < doubledEnergy u 0 := by
    rw [h.graph_energy]
    exact sub_pos.mp hd
  obtain ⟨c,hc',hes⟩ := (h.escape_iff hu hT).mp hgraph
  obtain ⟨hns,hdiv⟩ := Escape.terminal (u := u) hT hc' hes
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ ht s _ => smooth_domains hu ht s)
  exact ⟨radius_finite_of_integral hu hT hγ hγ' hr hw hb hi,hns,hdiv,p,q,h,hd,
    sub_lt_self _ hpos,hc⟩

/-- An upper bound for M implies the integral criterion, and yields the
sharper mass constant at the true radius and energy defect. -/
theorem critical_mass_escape (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hγ : 0 < γ) (hγ' : γ < 1) (hr : 0 < r) (hw : Data (weight γ b) r u₀ u₁)
    (hb : unbounded T u)
    (hm : ∀ᶠ y in 𝓝[>] (0:ℝ), M u (T-y) ≤ C * rate γ b y) :
    0 < radius (weight γ b) u₀ u₁ ∧ NoStrongTrace u T ∧
    (∀ σ : ℝ, 0 < σ →
      Tendsto (fun t => normSq (1 / 2 + σ) (u t) + normSq σ (velocity u t)) (𝓝[<] T) atTop) ∧
    ∃ p q, TracePair T u p q ∧ 0 < energyDefect u p q ∧
      energyDefect u p q < doubledEnergy u 0 ∧
      √((1+γ)/(1-γ) * radiusThreshold (energyDefect u p q) γ b
        (radius (weight γ b) u₀ u₁)) ≤ C := by
  have h₀ := sub_pos.mpr hγ'
  have hk : 0 < (1+γ)/(1-γ) := by positivity
  rw [← rate_profile_eq hγ' b] at hm
  have hi := mass_integral_upper (valid hu hT) hk hm (lt_add_one _)
  obtain ⟨hR,hns,hdiv,p,q,h,hd,hd',_⟩ :=
    critical_integral_escape hu hT hγ hγ' hr hw hb hi.frequently
  refine ⟨hR,hns,hdiv,p,q,h,hd,hd',?_⟩
  by_contra! hlt
  rw [rate_profile_eq hγ' b] at hm
  have hf := (h.critical_rates hd hu hT hγ hγ' hR hb).2.2 C hlt
  exact hf (hm.mono fun _ hx => hx.not_gt)

#print axioms radius_finite_of_integral
#print axioms TracePair.defect_of_integral
#print axioms critical_integral_escape
#print axioms critical_mass_escape

end Kirchhoff.Sharp
