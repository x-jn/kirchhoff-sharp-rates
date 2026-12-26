module

public import Kirchhoff.Gevrey.Necessary
public import Kirchhoff.PDE.Defect

@[expose] public section

/-!
# The physical energy coordinates of any smooth string

The weighted displacement is the positive square root of the Dirichlet
Laplacian applied to the displacement. The velocity is left unweighted.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary

variable {T : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

theorem strain_hasSum (hu : SmoothSolution u T u₀ u₁) (t : ℝ) (ht : t ∈ Ico 0 T) :
    HasSum (fun n => (freq n * coeff (u t) n)^2) ((Flow.physical T u).c t - 1) := by
  change HasSum _ (Comparison.stiffness T u t - 1)
  rw [Comparison.stiffness_eq hu ht, add_sub_cancel_left,
    Dirichlet.strain_eq_normSq (hu.spatial_C2 ht) (hu.boundary t ht).1 (hu.boundary t ht).2]
  simpa only [normSq, mode_half] using (hu.energy_domains t ht).1.2.hasSum

theorem phase_sums (hu : SmoothSolution u T u₀ u₁) (t : ℝ) (ht : t ∈ Ico 0 T) :
    Summable (fun n => (freq n * coeff (u t) n)^2) ∧
      Summable (fun n => coeff (velocity u t) n ^ 2) :=
  ⟨(strain_hasSum hu t ht).summable, summable_sq_coeff (hu.energy_domains t ht).2.1⟩

theorem phase_eq (hu : SmoothSolution u T u₀ u₁) (t : ℝ) (ht : t ∈ Ico 0 T) :
    Escape.phaseEnergy 1 (fun n => freq n * coeff (u t) n) (coeff (velocity u t)) =
      doubledEnergy u 0 := by
  rw [Escape.phaseEnergy, (strain_hasSum hu t ht).tsum_eq,
    (hasSum_sq_coeff (hu.energy_domains t ht).2.1).tsum_eq, one_mul, ← hu.conserved ht]
  simp only [Flow.physical, Comparison.stiffness_eq hu ht, add_sub_cancel_left, doubledEnergy]

end Kirchhoff.Sharp

#print axioms Kirchhoff.Sharp.strain_hasSum
#print axioms Kirchhoff.Sharp.phase_eq
