module

public import Kirchhoff.Sharp.NecessaryVirialSlope
public import Kirchhoff.Sharp.NecessaryVirialEstimate

@[expose] public section

/-!
# A terminal virial identity for any smooth string

The trace need only be known coordinate by coordinate. The energy
defect equals a Cesàro limit of a quadratic in the excess stiffness.
The primitive error is small compared with the interval length,
uniformly over all choices of the upper endpoint.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary Virial
open scoped Topology

variable {T : ℝ} {p q : ℕ → ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

theorem TracePair.virial_uniform (h : TracePair T u p q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) :
    let X := Flow.physical T u
    let a := terminalStiffness p
    let Δ := energyDefect u p q
    ∀ ε > 0, ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (T-y) T,
      |∫ t in (T-y)..s, Virial.residual a Δ (X.c t)| < ε*y := by
  intro X a Δ ε hε
  obtain ⟨K,hK⟩ := exists_gt (max 0 (X.E/(ε/2)))
  obtain ⟨hK₀,hK'⟩ := max_lt_iff.mp hK
  have hb : X.E/K + ε/2 < ε := by
    have hh : X.E/K < ε/2 := by
      rw [div_lt_iff₀ hK₀,mul_comm]
      exact (div_lt_iff₀ (half_pos hε)).mp hK'
    linarith only [hh]
  have hc : Continuous (Virial.residual a Δ) := by unfold Virial.residual; fun_prop
  filter_upwards [slope_uniform h hu hT hK₀ (half_pos hε),Ioo_mem_nhdsGT hT]
    with y he hy s hs
  exact (integral_bound (valid hu hT) hy hK₀ hc (half_pos hε).le he s hs).trans_lt
    (mul_lt_mul_of_pos_right hb hy.1)

theorem TracePair.virial_average (h : TracePair T u p q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) :
    let X := Flow.physical T u
    let a := terminalStiffness p
    let z := fun t => X.c t - a
    Tendsto (fun y => (∫ t in (T-y)..T, 2*a*z t + 3*(z t)^2/2) / y)
      (𝓝[>] (0:ℝ)) (𝓝 (energyDefect u p q)) := by
  intro X a z
  let Δ := energyDefect u p q
  let G := fun x => 2*a*(x-a) + 3*(x-a)^2/2
  have hc : Continuous G := by unfold G; fun_prop
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h.virial_uniform hu hT ε hε,Ioo_mem_nhdsGT hT] with y he hy
  have ht : T-y ∈ Ico 0 T := ⟨(sub_pos.mpr hy.2).le,sub_lt_self _ hy.1⟩
  have hi := Virial.interval_integrable (valid hu hT) ht hc
  have hh := he T ⟨ht.2.le,le_rfl⟩
  change |∫ t in (T-y)..T, Δ - G (X.c t)| < ε*y at hh
  rw [intervalIntegral.integral_sub intervalIntegrable_const hi,
    intervalIntegral.integral_const,sub_sub_cancel,smul_eq_mul] at hh
  let J := ∫ t in (T-y)..T, G (X.c t)
  change dist (J/y) Δ < ε
  have hy₀ := hy.1
  rw [Real.dist_eq,abs_sub_comm,show Δ - J/y = (y*Δ-J)/y by field_simp,
    abs_div,abs_of_pos hy₀,div_lt_iff₀ hy₀]
  exact hh

#print axioms TracePair.virial_uniform
#print axioms TracePair.virial_average

end Kirchhoff.Sharp
