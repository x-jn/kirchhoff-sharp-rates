module

public import Kirchhoff.Sharp.NecessaryVirialLow
public import Kirchhoff.Sharp.NecessaryDefectRates
public import Kirchhoff.Sharp.WeakTraceCenter

@[expose] public section

/-!
# Terminal virial slope and the energy defect

Removing the two low-frequency energies leaves a quadratic function
of the strain excess, up to an error tending uniformly to zero.
-/

noncomputable section
namespace Kirchhoff.Sharp.Virial

open Real Set Filter Necessary Escape
open scoped Topology

variable {T K y t ε : ℝ} {p q : ℕ → ℝ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

/-- Δ minus the quadratic in the excess z of stiffness over its
terminal low-frequency value a. -/
def residual (a Δ c : ℝ) := Δ - (2*a*(c-a) + 3*(c-a)^2/2)

private theorem high_hasSum {x : ℕ → ℝ} {b : ℝ} (hx : HasSum x b) :
    HasSum (fun n => high K y n * x n) (b - lowSum K y x) := by
  have hl : Summable (fun n => (1-high K y n) * x n) := by
    apply Summable.of_norm_bounded hx.summable.norm
    intro n
    rw [high]
    split_ifs <;> simp
  refine (hx.sub hl.hasSum).congr_fun fun n => ?_
  ring

theorem slope_eq (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (ht : t ∈ Ico 0 T) :
    let X := Flow.physical T u
    slope X K y t =
      (X.E - (X.c t - 1)^2 / 2 - (X.c t - 1) - lowKinetic X K y t)
        - X.c t * (X.c t - 1 - lowStrain X K y t) := by
  intro X
  have hs : HasSum (fun n => (freq n * X.q n t)^2) (X.c t - 1) := strain_hasSum hu t ht
  have hv : HasSum (fun n => X.p n t ^ 2) (X.E - (X.c t - 1)^2 / 2 - (X.c t - 1)) := by
    refine (((valid hu hT).energy t ht).sub hs).congr_fun fun n => ?_
    change X.p n t ^ 2 = X.e n t - (freq n * X.q n t)^2
    rw [Flow.e,mul_pow,add_sub_cancel_right]
  apply HasSum.tsum_eq
  refine ((high_hasSum (K := K) (y := y) hv).sub
    ((high_hasSum (K := K) (y := y) hs).mul_left (X.c t))).congr_fun fun n => ?_
  ring

private theorem discrepancy (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (ht : t ∈ Ico 0 T) :
    let X := Flow.physical T u
    |slope X K y t - residual (terminalStiffness p) (energyDefect u p q) (X.c t)| ≤
      |lowKinetic X K y t - ∑' n, q n ^ 2| + X.C * |lowStrain X K y t - ∑' n, p n ^ 2| := by
  intro X
  let v := lowKinetic X K y t - ∑' n, q n ^ 2
  let w := lowStrain X K y t - ∑' n, p n ^ 2
  have he : slope X K y t - residual (terminalStiffness p) (energyDefect u p q) (X.c t) =
      -v + X.c t * w := by
    unfold v w X
    rw [slope_eq hu hT ht]
    simp only [residual,terminalStiffness,energyDefect,phaseEnergy,Flow.physical]
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_neg,abs_mul,abs_of_pos ((valid hu hT).c_pos ht)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ((valid hu hT).upper t ht) (abs_nonneg _))

theorem slope_uniform (h : TracePair T u p q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (hK : 0 < K) (hε : 0 < ε) :
    let X := Flow.physical T u
    ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ s ∈ Ico (T-y) T,
      |slope X K y s - residual (terminalStiffness p) (energyDefect u p q) (X.c s)| ≤ ε := by
  intro X
  have hv := ((low_kinetic h hu hT hK).sub_const (∑' n, q n^2)).abs
  have hs := ((low_strain h hu hT hK).sub_const (∑' n, p n^2)).abs
  have he := hv.add (hs.const_mul X.C)
  simp only [sub_self,abs_zero,mul_zero,add_zero] at he
  have hf := strip_uniform (he.eventually_lt_const hε)
  filter_upwards [hf,Ioo_mem_nhdsGT hT] with y hy hy' s hs'
  have ht : s ∈ Ico 0 T := ⟨(sub_pos.mpr hy'.2).le.trans hs'.1,hs'.2⟩
  exact (discrepancy hu hT ht).trans (hy s hs').le

#print axioms slope_eq
#print axioms slope_uniform

end Kirchhoff.Sharp.Virial
