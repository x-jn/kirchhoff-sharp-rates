module

public import Kirchhoff.Sharp.AsymptoticAction

@[expose] public section

/-!
# A pointwise lifespan bound without spectral assumptions

The action of a mode is controlled by the first power of the mass.
A common integrating factor works for all modes. After summation its
derivative bounds the remaining lifespan from below at every time,
including the initial time.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter MeasureTheory Necessary
open scoped Topology

variable {X : Flow} {T s t : ℝ}

theorem majorant_mass (h : X.Valid T) : Majorant X T X.M := by
  refine ⟨h.M_cont, ?_⟩
  intro t ht
  have hc := h.c_pos ht
  have hm : 0 ≤ X.M t := Real.sqrt_nonneg _
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow, h.sq ht]
  exact (h.z_sq ht).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (h.vn _ ht)) (sq_nonneg _))

/-- Time integral of the mass itself. -/
def massLength (X : Flow) := Majorant.length X.M

theorem massLength_diverges (h : X.Valid T) (hb : X.Unbounded T) :
    Tendsto (massLength X) (𝓝[<] T) atTop :=
  (majorant_mass h).length_diverges h hb

/-- Every time in the smooth interval obeys the same lower bound.
There is no condition on the spectrum or on a terminal trace. -/
theorem pointwise_mass (h : X.Valid T) (hb : X.Unbounded T) (hs : s ∈ Ico 0 T) :
    4 ≤ √X.C * (T-s) * X.M s := by
  let B := √X.C * (X.M s * Majorant.damp X.M s)
  have hw := majorant_mass h
  have hsub : Ico s T ⊆ Ico 0 T := fun _ ht => ⟨hs.1.trans ht.1,ht.2⟩
  have hle := Majorant.remaining (a := 4) (w := X.M) (B := B) hs (hw.damp_zero h hb)
    (fun _ ht => ((hw.damp_deriv (hsub ht)).const_mul 4).congr_deriv (by ring))
    (fun _ ht => hw.mass_damped h hs (hsub ht) ht.1)
  apply (mul_le_mul_iff_of_pos_right (show 0 < Majorant.damp X.M s from exp_pos _)).mp
  unfold B at hle
  linarith only [hle]

theorem pointwise_lifespan {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (hb : unbounded T u) :
    Tendsto (fun t => ∫ v in (0:ℝ)..t, M u v) (𝓝[<] T) atTop ∧
    ∀ t ∈ Ico 0 T, 4 ≤ √(√(1 + 2 * doubledEnergy u 0)) * (T-t) * M u t :=
  ⟨massLength_diverges (valid hu hT) hb, fun _ ht => pointwise_mass (valid hu hT) hb ht⟩

/-- Unbounded mass necessarily diverges along the full left neighbourhood. -/
theorem mass_blowup {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (hb : unbounded T u) :
    Tendsto (M u) (𝓝[<] T) atTop := by
  let C := √(√(1 + 2 * doubledEnergy u 0))
  have hC : 0 < C := Real.sqrt_pos_of_pos (zero_lt_one.trans_le (valid hu hT).C_ge)
  apply tendsto_atTop.mpr
  intro B
  have hp : 0 < C * (|B| + 1) := by positivity
  have hδ : T - 4/(C * (|B| + 1)) < T := sub_lt_self _ (by positivity)
  filter_upwards [Ico_mem_nhdsLT hT, Ico_mem_nhdsLT hδ] with t ht hδt
  have ht' := (pointwise_lifespan hu hT hb).2 _ ht
  have hb' := (le_div_iff₀ hp).mp (show T - t ≤ 4/(C * (|B| + 1)) by
    linarith only [hδt.1])
  refine (le_abs_self B).trans ((le_add_of_nonneg_right zero_le_one).trans ?_)
  apply (mul_le_mul_iff_of_pos_left (mul_pos hC (sub_pos.mpr ht.2))).mp
  exact (show C * (T-t) * (|B| + 1) ≤ 4 by linarith only [hb']).trans ht'

#print axioms mass_blowup
#print axioms massLength_diverges
#print axioms pointwise_mass
#print axioms pointwise_lifespan

end Kirchhoff.Sharp
