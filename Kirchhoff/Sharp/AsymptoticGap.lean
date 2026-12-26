module

public import Kirchhoff.Sharp.AsymptoticDefect
public import Kirchhoff.Sharp.AsymptoticBands
public import Kirchhoff.Sharp.WeakTraceGraph

@[expose] public section

/-!
# The quantitative loss of energy for a matched upper clock

The defect bounds the supremum of all admitted radii, including when
that supremum is not itself admitted. Thus the physical clock alone
implies a positive loss in the weak trace and excludes strong traces.
No assumption on a terminal vector is needed.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary Dirichlet Gevrey
open scoped Topology

variable {T r C x₀ a : ℝ} {φ : ℝ → ℝ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ} {p q : ℕ → ℝ}
  {L : Shift} {d : ℕ → ℝ} {i : ℝ → ℕ}

theorem TracePair.gap_radius (ht : TracePair T u p q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hr : 0 < r) (hw : Data φ r u₀ u₁) (hb : unbounded T u)
    (hp : 0 < φ x₀) (hm : MonotoneOn φ (Ici x₀))
    (hC : 0 < C) (hclock : ∀ᶠ h in 𝓝[>] (0:ℝ), h ≤ C * continuousTail φ (M u (T-h))) :
    let Δ := doubledEnergy u 0 - graphEnergy ht.state
    let ρ := radius φ u₀ u₁
    IsLUB (radii φ u₀ u₁) ρ ∧ r ≤ ρ ∧
    0 < Δ ∧ min (4*ρ/C) ((4*ρ/C)^2) ≤ Δ ∧ 4*ρ ≤ C * max Δ √Δ := by
  rw [ht.graph_energy]
  let Δ := doubledEnergy u 0 - Escape.phaseEnergy 1 p q
  let ρ := radius φ u₀ u₁
  have hΔ : 0 < Δ := (defect_of_tail_upper hu hT hr hw hb hp hm hC hclock
    ht.coord ht.psum ht.qsum).1
  have hbound : C * max Δ √Δ / 4 ∈ upperBounds (radii φ u₀ u₁) := by
    intro R hR
    rcases eq_or_lt_of_le hR.1 with he|hR'
    · rw [← he]
      positivity
    have hb' := (defect_of_tail_upper hu hT hR' hR.2 hb hp hm hC hclock
      ht.coord ht.psum ht.qsum).2.2
    exact (le_div_iff₀' (by norm_num : (0:ℝ) < 4)).mpr hb'
  have hr' : r ∈ radii φ u₀ u₁ := ⟨hr.le,hw⟩
  have hlub : IsLUB (radii φ u₀ u₁) ρ := isLUB_csSup ⟨_,hr'⟩ ⟨_,hbound⟩
  have h₁ := (le_div_iff₀' (by norm_num : (0:ℝ) < 4)).mp (hlub.2 hbound)
  refine ⟨hlub,hlub.1 hr',hΔ,?_,h₁⟩
  have hρ := hr.trans_le (hlub.1 hr')
  rcases le_max_iff.mp ((div_le_iff₀' hC).mpr h₁) with h|h
  · exact (min_le_left ..).trans h
  exact (min_le_right ..).trans ((Real.le_sqrt (by positivity) hΔ.le).mp h)

def ClockGap (φ : ℝ → ℝ) (r C : ℝ) {T : ℝ} {u : ℝ → ℝ → ℝ}
    {u₀ u₁ : ℝ → ℝ} (hu : SmoothSolution u T u₀ u₁) : Prop :=
  let ρ := radius φ u₀ u₁
  IsLUB (radii φ u₀ u₁) ρ ∧ r ≤ ρ ∧ NoStrongTrace u T ∧
  ∃ z : EnergySpace,
    Tendsto (fun t => toWeakSpace ℝ _ (Trace.view (physicalPath u T hu.energy_domains t)))
      (𝓝[<] T) (𝓝 (toWeakSpace ℝ _ (Trace.view z))) ∧
    0 < graphEnergy z ∧
    (∀ σ : ℕ → ℝ, Tendsto σ atTop (𝓝[<] T) →
      ∀ y : EnergySpace, ¬ Tendsto (physicalPath u T hu.energy_domains ∘ σ) atTop (𝓝 y)) ∧
    let Δ := doubledEnergy u 0 - graphEnergy z
    0 < Δ ∧ min (4*ρ/C) ((4*ρ/C)^2) ≤ Δ ∧ 4*ρ ≤ C * max Δ √Δ

theorem clock_gap (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hr : 0 < r) (hw : Data φ r u₀ u₁) (hb : unbounded T u)
    (hp : 0 < φ x₀) (hm : MonotoneOn φ (Ici x₀))
    (hC : 0 < C) (hclock : ∀ᶠ h in 𝓝[>] (0:ℝ), h ≤ C * continuousTail φ (M u (T-h))) :
    ClockGap φ r C hu := by
  obtain ⟨p,q,ht⟩ := trace_pair hu hT
  obtain ⟨hs,hr',hΔ,hlo,hup⟩ := ht.gap_radius hu hT hr hw hb hp hm hC hclock
  have hg := sub_pos.mp hΔ
  have hpos := (ht.positive_iff hu hT).mpr ((valid hu hT).E_pos hb)
  exact ⟨hs,hr',(ht.defect_iff hu hT).mp hg,ht.state,ht.weak_graph hu hT,
    ht.graph_energy.symm ▸ hpos,fun _ hσ => ht.no_strong_of_defect hu hT hg hσ,
    hΔ,hlo,hup⟩

/-- The same conclusion follows from the band estimates alone once
a positive initial radius is available. -/
theorem Bands.clock_gap (h : Bands a L.w T u d i) (ha : 1 < a) (hT : 0 < T)
    (hW : Window a L φ) (hp : 0 < φ x₀) (hm : MonotoneOn φ (Ici x₀))
    (hu : SmoothSolution u T u₀ u₁) (hr : 0 < r) (hw : Data φ r u₀ u₁) :
    ∃ C > 0, (∀ᶠ t in 𝓝[<] T, T-t ≤ C * continuousTail φ (M u t)) ∧
      ClockGap φ r C hu := by
  obtain ⟨ht,_,_,_,C,hC,h'⟩ := h.continuous_clock ha hT hW hp hm
  have hun : unbounded T u := fun B =>
    ((eventually_mem_set.mpr (Ico_mem_nhdsLT hT)).and
      (ht.eventually (eventually_gt_atTop B))).exists
  have hclock := Flow.remaining_eventually (T := T)
    (P := fun k t => k ≤ C * continuousTail φ (M u t)) (h'.mono fun _ hx => hx.2)
  exact ⟨C,hC,h'.mono fun _ hx => hx.2,
    Kirchhoff.Sharp.clock_gap hu hT hr hw hun hp hm hC hclock⟩

#print axioms TracePair.gap_radius
#print axioms clock_gap
#print axioms Bands.clock_gap

end Kirchhoff.Sharp
