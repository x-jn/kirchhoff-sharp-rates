module

public import Kirchhoff.Sharp.WeakTraceGraph

@[expose] public section

/-!
# Exact nonlinear remainder at a weak terminal state

The squared distance from the terminal displacement contributes both
linearly and quadratically. The coefficient of the linear term is the
stiffness of the weak terminal state. No convergence of the instantaneous
stiffness is needed.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Set Filter Dirichlet Escape
open scoped Topology RealInnerProductSpace

/-- Doubled energy of the residual with baseline stiffness fixed by the
terminal displacement. -/
def remainderEnergy (z y : EnergySeq × EnergySeq) : ℝ :=
  ‖z.2-y.2‖^2 + (1+‖y.1‖^2) * ‖z.1-y.1‖^2 + (‖z.1-y.1‖^2)^2 / 2

private theorem energy_identity (z y : EnergySeq × EnergySeq) :
    let a := ⟪y.1,z.1⟫ - ‖y.1‖^2
    let b := ⟪y.2,z.2⟫ - ‖y.2‖^2
    remainderEnergy z y = Trace.energy z - Trace.energy y +
      2 * (a^2 - a * ‖z.1‖^2 - a - b) := by
  dsimp only [remainderEnergy, Trace.energy]
  rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_comm z.2 y.2, real_inner_comm z.1 y.1]
  ring

private theorem residual_tendsto {ι : Type*} {l : Filter ι}
    {z : ι → EnergySeq × EnergySeq} {y : EnergySeq × EnergySeq} {E : ℝ}
    (he : ∀ᶠ i in l, Trace.energy (z i) = E)
    (hp : ∀ n, Tendsto (fun i => (z i).1 n) l (𝓝 (y.1 n)))
    (hq : ∀ n, Tendsto (fun i => (z i).2 n) l (𝓝 (y.2 n))) :
    Tendsto (fun i => remainderEnergy (z i) y) l (𝓝 (E - Trace.energy y)) := by
  let a := fun i => ⟪y.1, (z i).1⟫ - ‖y.1‖^2
  let b := fun i => ⟪y.2, (z i).2⟫ - ‖y.2‖^2
  have hb : ∀ᶠ i in l, ‖(z i).1‖ ≤ E + 1 ∧ ‖(z i).2‖ ≤ E + 1 ∧ ‖(z i).1‖^2 ≤ E := by
    filter_upwards [he] with i hi
    rw [← hi, Trace.energy]
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith only [sq_nonneg ‖(z i).1‖, sq_nonneg ‖(z i).2‖,
      sq_nonneg (‖(z i).1‖^2), sq_nonneg (‖(z i).1‖ - 1/2), sq_nonneg (‖(z i).2‖ - 1/2)]
  have ha₀ : Tendsto a l (𝓝 0) := by
    have h := Trace.inner_tendsto (x := fun i => (z i).1) (y := y.1)
      (hb.mono fun _ hi => hi.1) hp y.1
    have ht := h.sub_const (‖y.1‖^2)
    rw [real_inner_self_eq_norm_sq, sub_self] at ht
    exact ht
  have hb₀ : Tendsto b l (𝓝 0) := by
    have h := Trace.inner_tendsto (x := fun i => (z i).2) (y := y.2)
      (hb.mono fun _ hi => hi.2.1) hq y.2
    have ht := h.sub_const (‖y.2‖^2)
    rw [real_inner_self_eq_norm_sq, sub_self] at ht
    exact ht
  have hprod : Tendsto (fun i => a i * ‖(z i).1‖^2) l (𝓝 0) := by
    apply ha₀.zero_mul_isBoundedUnder_le
    refine ⟨E, eventually_map.mpr ?_⟩
    filter_upwards [hb] with i hi
    simpa only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖(z i).1‖)] using hi.2.2
  have ht := (tendsto_const_nhds (x := E - Trace.energy y)).add
    (((((ha₀.pow 2).sub hprod).sub ha₀).sub hb₀).const_mul 2)
  simp only [zero_pow (by decide : 2 ≠ 0), sub_zero, mul_zero, add_zero] at ht
  apply ht.congr'
  filter_upwards [he] with i hi
  rw [energy_identity, hi]

variable {T : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ} {p q : ℕ → ℝ}

theorem TracePair.residual (h : TracePair T u p q) (hu : SmoothSolution u T u₀ u₁)
    (hT : 0 < T) :
    Tendsto (fun t => remainderEnergy (energyPath u T hu.energy_domains t) h.vector)
      (𝓝[<] T) (𝓝 (doubledEnergy u 0 - phaseEnergy 1 p q)) := by
  have hm : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T := Ico_mem_nhdsLT hT
  rw [← h.energy]
  refine residual_tendsto (hm.mono (physical_energy_path hu)) ?_ ?_
  · intro n
    exact (h.coord n).1.congr' (hm.mono fun _ ht => (energyPath_fst hu.energy_domains ht n).symm)
  · intro n
    exact (h.coord n).2.congr' (hm.mono fun _ ht => (energyPath_snd hu.energy_domains ht n).symm)

def graphRemainder (z y : EnergySpace) : ℝ :=
  ‖z.2 - y.2‖^2 + (1+‖y.1.val.2‖^2) * ‖z.1.val.2 - y.1.val.2‖^2 +
    (‖z.1.val.2 - y.1.val.2‖^2)^2 / 2

theorem graphRemainder_eq (z y : EnergySpace) :
    graphRemainder z y = remainderEnergy (coordinates z) (coordinates y) := by
  simp only [graphRemainder, remainderEnergy, coordinates_apply, ← map_sub,
    LinearIsometryEquiv.norm_map]

theorem TracePair.graph_remainder (h : TracePair T u p q) (hu : SmoothSolution u T u₀ u₁)
    (hT : 0 < T) :
    Tendsto (fun t => graphRemainder (physicalPath u T hu.energy_domains t) h.state)
      (𝓝[<] T) (𝓝 (doubledEnergy u 0 - graphEnergy h.state)) := by
  rw [h.graph_energy]
  apply (h.residual hu hT).congr
  intro t
  have he := congrFun (coordinates_physicalPath hu.energy_domains) t
  rw [Function.comp_apply] at he
  rw [graphRemainder_eq, h.repr, he]

end Kirchhoff.Sharp

#print axioms Kirchhoff.Sharp.TracePair.residual
#print axioms Kirchhoff.Sharp.TracePair.graph_remainder
