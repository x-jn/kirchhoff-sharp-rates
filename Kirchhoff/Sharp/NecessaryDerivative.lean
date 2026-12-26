module

public import Kirchhoff.Sharp.NecessaryDerivativeSum
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

/-!
# Strong left derivative of the terminal displacement

The weak velocity trace is the left derivative in the physical Hilbert
space of the displacement extended by its terminal trace. This remains
valid in the presence of an energy defect.
-/

noncomputable section
namespace Kirchhoff.Sharp.TracePair

open Real Set Filter Necessary Dirichlet
open scoped Topology

variable {T : ℝ} {p q : ℕ → ℝ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

private theorem first_coord (h : TracePair T u p q) (n : ℕ) :
    sineBasis.repr h.state.1.val.1 n = p n / freq n := by
  have hp : sineBasis.repr h.state.1.val.2 n = p n :=
    congrArg (fun z : EnergySeq × EnergySeq => z.1 n) h.repr
  have hd := h.state.1.property n
  rw [show (2:ℝ)*(1/2) = 1 by norm_num,Real.rpow_one] at hd
  exact (eq_div_iff (freq_pos n).ne').mpr ((mul_comm _ _).trans (hd.symm.trans hp))

theorem displacement_quotient (h : TracePair T u p q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) :
    Tendsto (fun t => (T-t)⁻¹ •
      (h.state.1.val.1 - (physicalPath u T hu.energy_domains t).1.val.1))
      (𝓝[<] T) (𝓝 h.state.2) := by
  let D := fun t => (T-t)⁻¹ •
    (h.state.1.val.1 - (physicalPath u T hu.energy_domains t).1.val.1)
  have hn : Tendsto (fun t => ‖D t - h.state.2‖^2) (𝓝[<] T) (𝓝 0) := by
    apply (h.modal_derivative_sq hu hT).congr'
    filter_upwards [Ico_mem_nhdsLT hT] with t ht
    refine ((hasSum_repr_sq sineBasis (D t - h.state.2)).congr_fun ?_).tsum_eq
    intro n
    have hv : sineBasis.repr h.state.2 n = q n :=
      congrArg (fun z : EnergySeq × EnergySeq => z.2 n) h.repr
    have hu' : sineBasis.repr (physicalPath u T hu.energy_domains t).1.val.1 n =
        coeff (u t) n := by
      rw [(physicalPath_apply hu.energy_domains ht).1, sineBasis_repr_toLp]
    change TerminalDifference.error (Flow.physical T u) T p q t n ^ 2 =
      (sineBasis.repr (D t - h.state.2) n)^2
    simp only [D,map_sub,map_smul,FunLike.coe_sub,FunLike.coe_smul,Pi.sub_apply,
      Pi.smul_apply,smul_eq_mul,first_coord h n,hu',hv]
    change ((p n / freq n - coeff (u t) n) / (T-t) - q n)^2 = _
    rw [div_eq_mul_inv _ (T-t),mul_comm _ (T-t)⁻¹]
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [dist_eq_norm,Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hn.sqrt

/-- The original displacement on the physical interval with its weak trace at the endpoint. -/
def closedDisplacement (h : TracePair T u p q) (hu : SmoothSolution u T u₀ u₁)
    (t : ℝ) : H :=
  if t = T then h.state.1.val.1 else (physicalPath u T hu.energy_domains t).1.val.1

/-- Every smooth solution has a strong left derivative of the extended
displacement in the physical `L²` space, equal to the weak velocity trace. -/
theorem strong_left_derivative (h : TracePair T u p q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) :
    HasDerivWithinAt (h.closedDisplacement hu) h.state.2 (Iic T) T := by
  have hid : Iic T \ {T} = Iio T := by ext t; simp [lt_iff_le_and_ne]
  rw [hasDerivWithinAt_iff_tendsto_slope,hid]
  apply (h.displacement_quotient hu hT).congr'
  filter_upwards [Ico_mem_nhdsLT hT] with t ht
  rw [slope_comm,slope_def_module]
  simp [closedDisplacement, ht.2.ne]

#print axioms displacement_quotient
#print axioms strong_left_derivative

end Kirchhoff.Sharp.TracePair
