module

public import Kirchhoff.Sharp.AsymptoticEffective
public import Kirchhoff.Sharp.AsymptoticInverseClock
public import Kirchhoff.Sharp.NecessaryDefectClock

@[expose] public section

/-!
# Replacing the energy by the defect in the inverse and peak clocks

Any strict positive upper bound D on the escaping energy gives the
same clocks with coefficient D. At the generalized inverse the mass
estimate now has zero additive remainder.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter MeasureTheory Necessary
open scoped Topology

variable {T D r z x₀ c A C : ℝ} {G φ : ℝ → ℝ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ} {p q : ℕ → ℝ}

theorem DefectBudget.generalized_clock (hD : DefectBudget (Flow.physical T u) T D)
    (hpos : 0 < D) (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hw : Data φ r u₀ u₁) (hb : unbounded T u)
    (hg : Tendsto G atTop atTop) (hm : MonotoneOn G (Ici x₀))
    (hG : ∀ᶠ N in atTop, ∀ n, N ≤ freq n → G N ≤ freq n * φ (freq n))
    (hz : 0 < z) (hz' : z < 4*r) :
    let N := fun h => costInverse G x₀ (I T u h/z)
    Tendsto N (𝓝[>] (0:ℝ)) atTop ∧
    ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < N h ∧
      M u (T-h)^2 ≤ D * (N h)^2 ∧
      IntegrableOn (fun v => G v / v^3) (Ioi (N h)) ∧
      2*z * (∫ v in Ioi (N h), G v / v^3) - I T u h/(N h)^2 ≤ D*h := by
  obtain ⟨_,_,hi⟩ := hD.continuous_cost hpos hu hT hw hb hg hm hG hz hz'
  have hcut := hD.cutoff hu hT hw hb hG hz hz'
  have hclock := hD.positive_clock hpos hu hT hw hb hm hG hz hz'
  simpa only [add_zero] using inverse_clock_bounds (D := D) (B := 0) (valid hu hT) hb
    hg hm hz (by simpa only [add_zero] using hcut) (hi.mono fun _ h => h.1)
    (hclock.mono fun _ h => h.2)

theorem DefectBudget.costTail_peaks (hD : DefectBudget (Flow.physical T u) T D)
    (hpos : 0 < D) (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hw : Data φ r u₀ u₁) (hb : unbounded T u)
    (hg : Tendsto G atTop atTop) (hm : MonotoneOn G (Ici x₀))
    (hG : ∀ᶠ N in atTop, ∀ n, N ≤ freq n → G N ≤ freq n * φ (freq n))
    (hc : 0 < c) (hE : c * D < 4*r)
    (hA : 0 < A) (hA' : c * A^2 < 4*r) (L : ℝ) :
    ∃ᶠ h in 𝓝[>] (0:ℝ), h < T ∧ L < M u (T-h)/A ∧
      IntegrableOn (fun v => G v / v^3) (Ioi (M u (T-h)/A)) ∧
      0 < costTail G (M u (T-h)/A) ∧ c * costTail G (M u (T-h)/A) < h :=
  costTail_peaks_of_estimates (valid hu hT) hg hm hpos
    (fun _ hz hz' => hD.continuous_cost hpos hu hT hw hb hg hm hG hz hz') hc hE hA hA' L

theorem DefectBudget.effectiveTail_peaks (hD : DefectBudget (Flow.physical T u) T D)
    (hpos : 0 < D) (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hw : Data φ r u₀ u₁) (hb : unbounded T u)
    (hp : 0 < φ x₀) (hm : MonotoneOn φ (Ici x₀))
    (hc : 0 < c) (hE : c * D < 4*r)
    (hA : 0 < A) (hA' : c * A^2 < 4*r) (L : ℝ) :
    ∃ᶠ h in 𝓝[>] (0:ℝ), let N := M u (T-h)/A
      h < T ∧ L < N ∧ IntegrableOn (fun v => φ v / v^2) (Ioi N) ∧
        0 < continuousTail φ N ∧ c * (2 * continuousTail φ N - φ N/N) < h := by
  obtain ⟨hg,hm'⟩ := spectral_cost_mono hp hm
  apply effectiveTail_peaks_of_estimates (valid hu hT) hpos _ hp hm hc hE hA hA' L
  exact fun _ hz hz' => hD.continuous_cost hpos hu hT hw hb hg hm'
    (spectral_cost_admissible hp hm) hz hz'

theorem DefectBudget.effective_radius_bound (hD : DefectBudget (Flow.physical T u) T D)
    (hpos : 0 < D) (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hw : Data φ r u₀ u₁) (hb : unbounded T u)
    (hp : 0 < φ x₀) (hm : MonotoneOn φ (Ici x₀))
    (hC : 0 < C) (hclock : ∀ᶠ h in 𝓝[>] (0:ℝ), h ≤ C * continuousTail φ (M u (T-h))) :
    4*r ≤ C * max D √D := by
  obtain ⟨hg,hm'⟩ := spectral_cost_mono hp hm
  apply effective_radius_bound_of_estimates (valid hu hT) hpos _ hp hm hC hclock
  exact fun _ hz hz' => hD.continuous_cost hpos hu hT hw hb hg hm'
    (spectral_cost_admissible hp hm) hz hz'

/-- For a matched upper clock the defect has an explicit positive
lower bound. Only coordinate convergence and square summability of
the limiting energy coordinates are needed for this conclusion. -/
theorem defect_of_tail_upper (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hr : 0 < r) (hw : Data φ r u₀ u₁) (hb : unbounded T u)
    (hp : 0 < φ x₀) (hm : MonotoneOn φ (Ici x₀))
    (hC : 0 < C) (hclock : ∀ᶠ h in 𝓝[>] (0:ℝ), h ≤ C * continuousTail φ (M u (T-h)))
    (hl : ∀ n, Tendsto (fun t => freq n * coeff (u t) n) (𝓝[<] T) (𝓝 (p n)) ∧
      Tendsto (fun t => coeff (velocity u t) n) (𝓝[<] T) (𝓝 (q n)))
    (h₁ : Summable (fun n => p n ^ 2)) (h₂ : Summable (fun n => q n ^ 2)) :
    let Δ := doubledEnergy u 0 - Escape.phaseEnergy 1 p q
    0 < Δ ∧ min (4*r/C) ((4*r/C)^2) ≤ Δ ∧ 4*r ≤ C * max Δ √Δ := by
  let Δ := doubledEnergy u 0 - Escape.phaseEnergy 1 p q
  have hR : 0 < 4*r/C := by positivity
  have hR' := lt_min hR (pow_pos hR 2)
  have hlower : min (4*r/C) ((4*r/C)^2) ≤ Δ := by
    by_contra! hlt
    obtain ⟨D,hD,hD'⟩ := exists_between (max_lt hlt hR')
    obtain ⟨hΔ,hpos⟩ := max_lt_iff.mp hD
    obtain ⟨hd,hd'⟩ := lt_min_iff.mp hD'
    have hbudget := DefectBudget.of_trace hu hT hl h₁ h₂ hΔ
    have hbound := hbudget.effective_radius_bound hpos hu hT hw hb hp hm hC hclock
    exact ((lt_div_iff₀' hC).mp (max_lt hd ((Real.sqrt_lt' hR).mpr hd'))).not_ge hbound
  refine ⟨hR'.trans_le hlower,hlower,(div_le_iff₀' hC).mp ?_⟩
  rcases min_le_iff.mp hlower with hd|hd
  · exact hd.trans (le_max_left ..)
  · exact (Real.le_sqrt_of_sq_le hd).trans (le_max_right ..)

#print axioms DefectBudget.generalized_clock
#print axioms DefectBudget.costTail_peaks
#print axioms DefectBudget.effectiveTail_peaks
#print axioms DefectBudget.effective_radius_bound
#print axioms defect_of_tail_upper

end Kirchhoff.Sharp
