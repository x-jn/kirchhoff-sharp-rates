module

public import Kirchhoff.Sharp.NecessaryVirialSlope

@[expose] public section

/-!
# Equilibrium stiffness determined by the terminal trace

On the physical interval the residual has exactly one root at or
above the terminal low-mode stiffness. The residual controls the
distance from this root, including when the instantaneous stiffness
falls below the limiting low-mode value.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary Virial
open scoped Topology

variable {T a Δ c C L δ : ℝ} {p q : ℕ → ℝ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

private theorem balance_factor (ha : 1 ≤ a) (hL : L ∈ Icc a C)
    (hr : Virial.residual a Δ L = 0) (hc : c ∈ Icc 1 C) :
    let d := 3*(c+L)/2 - a
    2 ≤ d ∧ d ≤ 3*C ∧ Virial.residual a Δ c = d*(L-c) := by
  intro d
  unfold Virial.residual at hr ⊢
  unfold d
  refine ⟨?_,?_,?_⟩ <;> linarith only [ha,hL.1,hL.2,hc.1,hc.2,hr]

theorem TracePair.virial_root (h : TracePair T u p q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) :
    ∃! L ∈ Icc (terminalStiffness p) (Flow.physical T u).C,
      Virial.residual (terminalStiffness p) (energyDefect u p q) L = 0 := by
  let X := Flow.physical T u
  let a := terminalStiffness p
  let Δ := energyDefect u p q
  have ha : 1 ≤ a := terminalStiffness_ge p
  have hD : 0 ≤ Δ := h.defect_nonneg
  have hC : 0 < X.C := zero_lt_one.trans_le (valid hu hT).C_ge
  have he : a^2 + 2*Δ ≤ X.C^2 := by
    have hp : 0 < 1 + 2*X.E := sqrt_pos.mp hC
    rw [Flow.C,sq_sqrt hp.le]
    have hq : 0 ≤ ∑' n, q n^2 := tsum_nonneg fun _ => sq_nonneg _
    simp only [a,terminalStiffness,Δ,energyDefect,Escape.phaseEnergy,X,Flow.physical]
    linarith only [hq]
  have hl : a ≤ X.C :=
    le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ) ≠ 0) hC.le (by linarith only [hD,he])
  have hc : Continuous (Virial.residual a Δ) := by unfold Virial.residual; fun_prop
  have hneg : Virial.residual a Δ X.C ≤ 0 := by
    unfold Virial.residual
    linarith only [he,mul_nonneg hC.le (sub_nonneg.mpr hl)]
  have hpos : 0 ≤ Virial.residual a Δ a := by simpa [Virial.residual] using hD
  obtain ⟨L,hL,hr⟩ := intermediate_value_Icc' hl hc.continuousOn
    (show 0 ∈ Icc (Virial.residual a Δ X.C) (Virial.residual a Δ a) from ⟨hneg,hpos⟩)
  refine ⟨L,⟨hL,hr⟩,?_⟩
  rintro c ⟨hc',hr'⟩
  obtain ⟨hd,_,he'⟩ := balance_factor ha hL hr ⟨ha.trans hc'.1,hc'.2⟩
  exact (sub_eq_zero.mp ((mul_eq_zero.mp (he'.symm.trans hr')).resolve_left
    (ne_of_gt (lt_of_lt_of_le zero_lt_two hd)))).symm

theorem Virial.wall (ha : 1 ≤ a) (hL : L ∈ Icc a C)
    (hr : Virial.residual a Δ L = 0) (hc : c ∈ Icc 1 C) (hδ : 0 ≤ δ) :
    (c ≤ L+δ → 2*√L*(|c-L|/√L) ≤ 6*C*δ + Virial.residual a Δ c) ∧
    (L-δ ≤ c → 2*√L*(|c-L|/√L) ≤ 6*C*δ - Virial.residual a Δ c) := by
  let d := 3*(c+L)/2 - a
  obtain ⟨hd,hd',he⟩ := balance_factor ha hL hr hc
  have hd₀ : 0 ≤ d := zero_le_two.trans hd
  have hl := zero_lt_one.trans_le (ha.trans hL.1)
  have hm := mul_le_mul_of_nonneg_right hd' hδ
  have hp := mul_nonneg (zero_le_one.trans hc.1 |>.trans hc.2) hδ
  have hv : 2*√L*(|c-L|/√L) ≤ |Virial.residual a Δ c| := by
    rw [he,abs_mul,abs_of_nonneg hd₀,abs_sub_comm L c,
      show 2*√L*(|c-L|/√L) = 2*|c-L| by field_simp]
    exact mul_le_mul_of_nonneg_right hd (abs_nonneg _)
  constructor
  · intro hu
    apply hv.trans
    have hx := mul_le_mul_of_nonneg_left hu hd₀
    unfold d at hx
    rw [he,abs_le]
    constructor <;> linarith only [hx,hp,hm]
  · intro hv'
    apply hv.trans
    have hx := mul_le_mul_of_nonneg_left hv' hd₀
    unfold d at hx
    rw [he,abs_le]
    constructor <;> linarith only [hx,hp,hm]

#print axioms TracePair.virial_root
#print axioms Virial.wall

end Kirchhoff.Sharp
