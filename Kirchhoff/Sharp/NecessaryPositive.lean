module

public import Kirchhoff.Sharp.NecessaryLevels
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-!
# Positive-part form of the continuous clock

Replacing each cost by the larger of that cost and the present value
of the integral removes the need to select a crossing frequency.
Subtracting the integral of the constant exactly cancels the lower
boundary term in the passage estimate.
-/

noncomputable section
namespace Kirchhoff.Sharp.ClockIntegral

open Real Set Filter MeasureTheory Necessary
open scoped Topology

variable {X : Flow} {T t N z E : ℝ} {G : ℝ → ℝ}

theorem inverse_cube (hN : 0 < N) (D : ℝ) :
    IntegrableOn (fun v => D / v^3) (Ioi N) ∧ 2 * (∫ v in Ioi N, D / v^3) = D / N^2 := by
  have he : EqOn (fun v => D * v ^ (-3:ℝ)) (fun v => D / v^3) (Ioi N) := by
    intro x hx
    have hx' : 0 < x := hN.trans hx
    change D * x ^ (-3:ℝ) = D / x^3
    rw [Real.rpow_neg hx'.le, show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast,
      div_eq_mul_inv]
  have hl : (-3:ℝ) < -1 := by norm_num
  have hI : IntegrableOn (fun v => D * v ^ (-3:ℝ)) (Ioi N) :=
    (integrableOn_Ioi_rpow_of_lt hl hN).const_mul D
  refine ⟨hI.congr_fun he measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul,
    integral_Ioi_rpow_of_lt hl hN, show (-3+1:ℝ) = -2 by norm_num,
    Real.rpow_neg hN.le, Real.rpow_two]
  field_simp

/-- Clipping the cost at the current integral level removes the
condition that this level be below the first spectral cost. -/
theorem positive_part (h : X.Valid T) (hu : X.Unbounded T) (ht : t ∈ Ico 0 T)
    (hE : 0 < E) (hz : 0 < z) (hN : 0 < N) (hm : MonotoneOn G (Ici N))
    (hs : ∀ x ≥ N, ∀ v ∈ Ico t T, X.F v ≤ z*G x → X.M2 v ≤ E*x^2) :
    IntegrableOn (fun v => max (z*G v - X.F t) 0 / v^3) (Ioi N) ∧
      2 * (∫ v in Ioi N, max (z*G v - X.F t) 0 / v^3) ≤ E*(T-t) := by
  let L := fun x => max (z*G x) (X.F t)
  have hL : MonotoneOn L (Ici N) :=
    fun _ hx _ hy hxy => max_le_max (mul_le_mul_of_nonneg_left (hm hx hy hxy) hz.le) le_rfl
  have hp : 0 ≤ L N := (h.F_nonneg ht).trans (le_max_right _ _)
  have h₀ : X.F t ≤ 1 * L N := by rw [one_mul]; exact le_max_right _ _
  have hs' (x : ℝ) (hx : N ≤ x) (hl : X.F t < 1 * L x) (v : ℝ) (hv : v ∈ Ico t T)
      (hF : X.F v ≤ 1 * L x) : X.M2 v ≤ E*x^2 := by
    rw [one_mul] at hl hF
    have hh : X.F t < z*G x := (lt_max_iff.mp hl).resolve_right (lt_irrefl _)
    rw [show L x = z*G x from max_eq_left hh.le] at hF
    exact hs x hx v hv hF
  obtain ⟨hi,hb⟩ := bound h hu ht hE zero_lt_one hN hp hL h₀ hs'
  obtain ⟨hi₀,hb₀⟩ := inverse_cube hN (X.F t)
  have he : (fun v => max (z*G v - X.F t) 0 / v^3) =
      (fun v => L v / v^3 - X.F t / v^3) := by
    funext v
    rw [← sub_div, show L v = max (z*G v) (X.F t) from rfl, ← max_sub_sub_right, sub_self]
  rw [he]
  refine ⟨hi.sub hi₀,?_⟩
  rw [integral_sub hi hi₀]
  linarith only [hb,hb₀]

variable {z' : ℝ}

/-- The strict increase of the spectral multiplier compensates
for the additive error in the high-frequency cutoff. -/
theorem positive_exact (h : X.Valid T) (hu : X.Unbounded T) (ht : t ∈ Ico 0 T)
    (hz : 0 < z) (hz' : z < z') (hN : 0 < N) (hm : MonotoneOn G (Ici N))
    (hs : ∀ x ≥ N, ∀ v ∈ Ico t T, X.F v ≤ z'*G x → X.M2 v ≤ z'/z * X.E*x^2) :
    IntegrableOn (fun v => max (z*G v - X.F t) 0 / v^3) (Ioi N) ∧
      2 * (∫ v in Ioi N, max (z*G v - X.F t) 0 / v^3) ≤ X.E*(T-t) := by
  have he := h.E_pos hu
  have hz₀ := hz.trans hz'
  have hh : 0 < z'/z * X.E := by positivity
  obtain ⟨hi',hb⟩ := positive_part h hu ht hh hz₀ hN hm hs
  have hs' (x : ℝ) (hx : N ≤ x) (v : ℝ) (hv : v ∈ Ico t T) (hF : X.F v ≤ z*G x) :
      X.M2 v ≤ z'/z * X.E*x^2 := by
    have hp := (h.F_nonneg ⟨ht.1.trans hv.1,hv.2⟩).trans hF
    exact hs x hx v hv (hF.trans (mul_le_mul_of_nonneg_right hz'.le
      (nonneg_of_mul_nonneg_right hp hz)))
  have hi := (positive_part h hu ht hh hz hN hm hs').1
  have hr := (one_lt_div hz).mpr hz'
  have hr₀ := zero_lt_one.trans hr
  refine ⟨hi,?_⟩
  have hle (v : ℝ) (hv : v ∈ Ioi N) :
      z'/z * (max (z*G v - X.F t) 0 / v^3) ≤ max (z'*G v - X.F t) 0 / v^3 := by
    have hv' : 0 < v := hN.trans hv
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [mul_max_of_nonneg _ _ hr₀.le, mul_zero, mul_sub, ← mul_assoc,
      div_mul_cancel₀ z' hz.ne']
    exact max_le_max (sub_le_sub_left (le_mul_of_one_le_left (h.F_nonneg ht) hr.le) _) le_rfl
  have hcomp := setIntegral_mono_on (hi.const_mul (z'/z)) hi' measurableSet_Ioi hle
  rw [integral_const_mul] at hcomp
  apply (mul_le_mul_iff_of_pos_left hr₀).mp
  linarith only [hcomp,hb]

#print axioms positive_exact
#print axioms positive_part

end Kirchhoff.Sharp.ClockIntegral
