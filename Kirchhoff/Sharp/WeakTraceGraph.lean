module

public import Kirchhoff.Sharp.WeakTrace
public import Kirchhoff.Analysis.Trace

@[expose] public section

/-!
# Weak terminal convergence and the energy defect

We identify the modal limit with the weak limit in the physical graph
space. Conservation at the endpoint is equivalent to norm convergence.
A positive defect excludes strong limits along every nontrivial subnet.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Set Filter Dirichlet Escape
open scoped Topology

variable {T : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ} {p q : ℕ → ℝ}

def graphEnergy (z : EnergySpace) :=
  ‖z.2‖ ^ 2 + ‖z.1.val.2‖ ^ 2 + (‖z.1.val.2‖ ^ 2) ^ 2 / 2

theorem physical_energy_path (hu : SmoothSolution u T u₀ u₁)
    (t : ℝ) (ht : t ∈ Ico 0 T) :
    Trace.energy (energyPath u T hu.energy_domains t) = doubledEnergy u 0 := by
  rw [Trace.energy_eq, Rescale.traceEnergy]
  simp only [energyPath_fst hu.energy_domains ht, energyPath_snd hu.energy_domains ht]
  simpa only [phaseEnergy, one_mul] using phase_eq hu t ht

namespace TracePair

def vector (h : TracePair T u p q) : EnergySeq × EnergySeq :=
  (⟨p, mem_energySeq_iff.mpr h.psum⟩, ⟨q, mem_energySeq_iff.mpr h.qsum⟩)

def state (h : TracePair T u p q) : EnergySpace := coordinates.symm h.vector

theorem repr (h : TracePair T u p q) : coordinates h.state = h.vector :=
  coordinates.apply_symm_apply _

theorem energy (h : TracePair T u p q) : Trace.energy h.vector = phaseEnergy 1 p q := by
  rw [Trace.energy_eq, phaseEnergy, one_mul]
  rfl

theorem graph_energy (h : TracePair T u p q) : graphEnergy h.state = phaseEnergy 1 p q := by
  have he : Trace.energy (coordinates h.state) = phaseEnergy 1 p q := by rw [h.repr, h.energy]
  simpa only [Trace.energy, coordinates_apply, LinearIsometryEquiv.norm_map, graphEnergy] using he

theorem weak_seq (h : TracePair T u p q) (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) :
    Tendsto (fun t => toWeakSpace ℝ _ (energyPath u T hu.energy_domains t))
      (𝓝[<] T) (𝓝 (toWeakSpace ℝ _ h.vector)) := by
  have hm : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T := Ico_mem_nhdsLT hT
  refine Trace.weak_of_energy (hm.mono (physical_energy_path hu)) ?_ ?_
  · intro n
    exact (h.coord n).1.congr' (hm.mono fun t ht => (energyPath_fst hu.energy_domains ht n).symm)
  · intro n
    exact (h.coord n).2.congr' (hm.mono fun t ht => (energyPath_snd hu.energy_domains ht n).symm)

theorem weak_graph (h : TracePair T u p q) (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) :
    Tendsto (fun t => toWeakSpace ℝ _ (Trace.view (physicalPath u T hu.energy_domains t)))
      (𝓝[<] T) (𝓝 (toWeakSpace ℝ _ (Trace.view h.state))) := by
  have ht := (WeakSpace.map Trace.synthesize).continuous.continuousAt.tendsto.comp (h.weak_seq hu hT)
  change Tendsto (fun t => toWeakSpace ℝ _ (Trace.synthesize (energyPath u T hu.energy_domains t)))
    (𝓝[<] T) (𝓝 (toWeakSpace ℝ _ (Trace.view h.state))) at ht
  simp only [Terminal.Approximation.view_path hu.energy_domains] at ht
  exact ht

theorem strong_iff (h : TracePair T u p q) (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) :
    Tendsto (physicalPath u T hu.energy_domains) (𝓝[<] T) (𝓝 h.state) ↔
      graphEnergy h.state = doubledEnergy u 0 := by
  have hm : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T := Ico_mem_nhdsLT hT
  rw [h.graph_energy, coordinates.isInducing.tendsto_nhds_iff,
    coordinates_physicalPath, h.repr]
  constructor
  · intro hs
    have ht := Trace.energy_continuous.continuousAt.tendsto.comp hs
    rw [h.energy] at ht
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr'
      (hm.mono fun t h₀ => (physical_energy_path hu t h₀).symm))
  · intro he
    rw [energyPath_tendsto_iff hu.energy_domains hm]
    have hv := hm.mono (phase_sums hu)
    have hh := hm.mono (phase_eq hu)
    exact strong_of_energy_le one_pos h.psum h.qsum (fun n => (h.coord n).1)
      (fun n => (h.coord n).2) hv hh he.ge

theorem no_strong_of_defect (h : TracePair T u p q) (hu : SmoothSolution u T u₀ u₁)
    (hT : 0 < T) (hg : graphEnergy h.state < doubledEnergy u 0)
    {ι : Type*} {l : Filter ι} [l.NeBot] {σ : ι → ℝ} (hσ : Tendsto σ l (𝓝[<] T))
    (z : EnergySpace) :
    ¬ Tendsto (physicalPath u T hu.energy_domains ∘ σ) l (𝓝 z) := by
  intro hz
  have ht := coordinates.continuous.continuousAt.tendsto.comp hz
  rw [← Function.comp_assoc, coordinates_physicalPath] at ht
  refine Trace.no_strong_of_gap (h.weak_seq hu hT) ?_ (sub_pos.mpr hg) hσ (coordinates z) ht
  filter_upwards [Ico_mem_nhdsLT hT] with t ht'
  rw [physical_energy_path hu t ht', h.energy, h.graph_energy]

theorem defect_iff (h : TracePair T u p q) (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) :
    graphEnergy h.state < doubledEnergy u 0 ↔ NoStrongTrace u T := by
  rw [Dirichlet.noStrongTrace_iff hT hu.energy_domains]
  constructor
  · exact fun hg z => h.no_strong_of_defect hu hT hg tendsto_id z
  · intro hn
    exact lt_of_le_of_ne (h.graph_energy.le.trans h.bound)
      (fun he => hn _ ((h.strong_iff hu hT).mpr he))

theorem escape_iff (h : TracePair T u p q) (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) :
    graphEnergy h.state < doubledEnergy u 0 ↔
      ∃ c > 0, Escapes (𝓝[<] T) (fun t n => freq n * coeff (u t) n)
        (fun t n => coeff (velocity u t) n) c := by
  have hm : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T := Ico_mem_nhdsLT hT
  rw [h.graph_energy]
  exact defect_iff_escape one_pos (fun n => (h.coord n).1)
    (fun n => (h.coord n).2) (hm.mono (phase_sums hu)) (hm.mono (phase_eq hu))
end TracePair

/-- The weak graph trace always exists. A strict defect is equivalent to
failure of the strong trace and excludes every strongly convergent
sequence of times approaching the endpoint. -/
theorem terminal_graph (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) :
    ∃ z : EnergySpace,
      Tendsto (fun t => toWeakSpace ℝ _ (Trace.view (physicalPath u T hu.energy_domains t)))
        (𝓝[<] T) (𝓝 (toWeakSpace ℝ _ (Trace.view z))) ∧
      (0 < graphEnergy z ↔ 0 < doubledEnergy u 0) ∧ graphEnergy z ≤ doubledEnergy u 0 ∧
      (Tendsto (physicalPath u T hu.energy_domains) (𝓝[<] T) (𝓝 z) ↔
        graphEnergy z = doubledEnergy u 0) ∧
      (graphEnergy z < doubledEnergy u 0 ↔ NoStrongTrace u T) ∧
      (graphEnergy z < doubledEnergy u 0 ↔
        ∃ c > 0, Escapes (𝓝[<] T) (fun t n => freq n * coeff (u t) n)
          (fun t n => coeff (velocity u t) n) c) ∧
      (graphEnergy z < doubledEnergy u 0 → ∀ r : ℕ → ℝ, Tendsto r atTop (𝓝[<] T) →
        ∀ y : EnergySpace, ¬ Tendsto (physicalPath u T hu.energy_domains ∘ r) atTop (𝓝 y)) := by
  obtain ⟨p,q,h⟩ := trace_pair hu hT
  refine ⟨h.state,h.weak_graph hu hT, ?_, h.graph_energy.le.trans h.bound, h.strong_iff hu hT,
    h.defect_iff hu hT, h.escape_iff hu hT, fun hg _ hr => h.no_strong_of_defect hu hT hg hr⟩
  rw [h.graph_energy]
  exact h.positive_iff hu hT

end Kirchhoff.Sharp

#print axioms Kirchhoff.Sharp.terminal_graph
#print axioms Kirchhoff.Sharp.TracePair.strong_iff
#print axioms Kirchhoff.Sharp.TracePair.no_strong_of_defect
