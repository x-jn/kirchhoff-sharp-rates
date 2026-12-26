module

public import Kirchhoff.Numerals
public import Kirchhoff.Sharp.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The endpoint coefficient for power-logarithmic data

This coefficient is a universal lower bound. The construction will
match the orders of the powers and logarithms, with its own constants.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Filter Set
open scoped Topology

section
attribute [local instance] Kirchhoff.numeralFour

/-- Explicit dependence on the admitted radius and the conserved
doubled physical energy. -/
def radiusThreshold (E γ b r : ℝ) :=
  let k := (1+γ)/(1-γ)
  let P := 1/(1-γ)
  (k/E)^k * (4*r*P^b)^(k+1)

end

variable {E γ b r c k P U : ℝ}

theorem radiusThreshold_pos (hE : 0 < E) (hγ : 0 < γ) (hγ' : γ < 1)
    (hr : 0 < r) : 0 < radiusThreshold E γ b r := by
  have h := sub_pos.mpr hγ'
  unfold radiusThreshold
  positivity

private theorem radius_factor (hk : 0 < k) (hE : 0 < E) (hU : 0 < U)
    (hP : k+1 = 2 * P) :
    (k/E)^k * U^(k+1) = E/k * (((k/E)*U)^P)^2 := by
  rw [← Real.rpow_mul_natCast (by positivity)]
  push_cast
  rw [mul_comm P, ← hP, Real.mul_rpow (by positivity) hU.le,
    Real.rpow_add_one (by positivity : (k/E) ≠ 0)]
  field_simp

private theorem subcritical_scale (hk : 0 < k) (hE : 0 < E) (hU : 0 < U)
    (hγ' : γ < 1) (hP : k+1 = 2 * (1/(1-γ)))
    (hc : c < (k/E)^k * U^(k+1)) :
    ∃ A > 0, c < E/k * A^2 ∧ A^(1-γ) < k/E * U := by
  let A₀ := (k/E*U)^(1/(1-γ):ℝ)
  have hp := sub_pos.mpr hγ'
  have hA₀ : 0 < A₀ := by unfold A₀; positivity
  have hh : Tendsto (fun x => x) (𝓝[<] A₀) (𝓝 A₀) :=
    tendsto_id'.mpr nhdsWithin_le_nhds
  rw [radius_factor hk hE hU hP] at hc
  have h₁ := ((hh.pow 2).const_mul (E/k)).eventually_const_lt hc
  obtain ⟨A,hA,h₁⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hA₀)).and h₁).exists
  refine ⟨A,hA.1,h₁,?_⟩
  apply (Real.rpow_lt_rpow hA.1.le hA.2 hp).trans_eq
  unfold A₀
  rw [one_div, Real.rpow_inv_rpow (by positivity) hp.ne']

/-- Simultaneously choose a frequency multiplier A, an exponential budget z
and a strict barrier coefficient B above any prescribed subcritical c. -/
theorem choose_barrier (hE : 0 < E) (hγ : 0 < γ) (hγ' : γ < 1) (hr : 0 < r)
    (hc : c < radiusThreshold E γ b r) :
    let k := (1+γ)/(1-γ)
    let P := 1/(1-γ)
    ∃ A > 0, ∃ z > 0, ∃ B > 0, z < 4*r ∧ c < B ∧
      E*A^2 < B*k ∧ B < z*A^2 * (A^(γ-1)*P^b) := by
  let k := (1+γ)/(1-γ)
  let P := 1/(1-γ)
  have hp := sub_pos.mpr hγ'
  have hk : 0 < k := by unfold k; positivity
  have hP : 0 < P := by unfold P; positivity
  have hU : 0 < 4*r*P^b := by positivity
  obtain ⟨A,hA,hA₁,hA₂⟩ := subcritical_scale hk hE hU hγ'
    (by unfold k; field_simp; ring) hc
  have hD : 0 < A^(γ-1)*P^b := by positivity
  have h₁ : E/k / (A^(γ-1)*P^b) < 4*r := by
    rw [show γ-1 = -(1-γ) by ring, Real.rpow_neg hA.le]
    field_simp at hA₂ ⊢
    linarith only [hA₂]
  obtain ⟨z,hz,hz'⟩ := exists_between h₁
  have h₂ : E/k*A^2 < z*A^2 * (A^(γ-1)*P^b) :=
    (mul_lt_mul_of_pos_right ((div_lt_iff₀ hD).mp hz) (sq_pos_of_pos hA)).trans_eq (by ring)
  obtain ⟨B,hB,hB'⟩ := exists_between h₂
  refine ⟨A,hA,z,lt_trans (by positivity) hz,B,lt_trans (by positivity) hB,
    hz',hA₁.trans hB,?_,hB'⟩
  rwa [div_mul_eq_mul_div, div_lt_iff₀ hk] at hB

#print axioms radiusThreshold_pos
#print axioms choose_barrier

end Kirchhoff.Sharp
