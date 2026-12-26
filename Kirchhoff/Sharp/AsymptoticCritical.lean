module

public import Kirchhoff.Sharp.AsymptoticAction
public import Kirchhoff.Sharp.AsymptoticSmooth
public import Kirchhoff.Sharp.Clock

@[expose] public section

/-!
# A pointwise lower bound at the regularity threshold

The series for the coefficient derivative is bounded by the first
frequency moment of the actions. Its absolute integral is a common
majorant for the amplitudes. No terminal regularity is needed.

The Green identity computation follows Jianuo Xu,
`Kirchhoff.Gevrey.NecessaryCoeff`, using velocity in the first slot.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter MeasureTheory Necessary Strip Comparison
open scoped Topology ContDiff

variable {X : Flow} {T s t : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

theorem smooth_Z_sum (hu : SmoothSolution u T u₀ u₁) (ht : t ∈ Ico 0 T) (σ : ℝ) :
    HasSum (fun n => freq n ^ (4*σ) * (Flow.physical T u).e n t) (Z σ u t) := by
  have hf := (smooth_domains hu ht (1/2+σ)).1
  have hg := (smooth_domains hu ht σ).2
  rw [Z, weightedEnergy_eq hf hg]
  refine (summable_weightedEnergy hf hg).hasSum.congr_fun fun n => ?_
  change freq n ^ (4*σ) * (coeff (velocity u t) n ^ 2 + freq n ^ 2 * coeff (u t) n ^ 2) = _
  rw [mul_pow, add_comm]

theorem critical_sum (hu : SmoothSolution u T u₀ u₁) (ht : t ∈ Ico 0 T) :
    HasSum (fun n => freq n * (Flow.physical T u).e n t) (Z (1/4) u t) := by
  simpa only [show (4:ℝ)*(1/4) = 1 by norm_num, Real.rpow_one] using smooth_Z_sum hu ht (1/4)

theorem stiffness_derivative_sum (hu : SmoothSolution u T u₀ u₁) (ht : t ∈ Ico 0 T) :
    let X := Flow.physical T u
    HasSum (fun n => 2 * (X.p n t * (freq n ^ 2 * X.q n t))) (X.z t) := by
  have hv := smooth_velocity hu.smooth
  have hv' : ContDiffOn ℝ ∞ (velocity u t) (Icc 0 π) :=
    hv.comp (f := fun x => (t, x)) (contDiffOn_const.prodMk contDiffOn_id)
      (fun _ hx => ⟨ht,hx⟩)
  have hi := integral_mul_laplacian (hv'.of_le (by simp))
    (hu.spatial_C2 ht) (hu.velocity_boundary ht).1 (hu.velocity_boundary ht).2
  have hpair : pair (dx T u t) (dx T (velocity u) t) =
      ∫ x in Ioo 0 π, velocity u t x * laplacian (u t) x := by
    rw [hi]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    dsimp only
    rw [(hasDerivAt_space hu.smooth ht hx).deriv, (hasDerivAt_space hv ht hx).deriv, mul_comm]
  have hs := hasSum_coeff_mul_coeff (hu.energy_domains t ht).2.1
    (memLp_laplacian (hu.spatial_C2 ht))
  rw [← hpair] at hs
  refine (hs.mul_left 2).congr_fun fun n => ?_
  rw [coeff_laplacian (hu.spatial_C2 ht) (hu.boundary _ ht).1 (hu.boundary _ ht).2]
  rfl

theorem majorant_speed (h : X.Valid T) : Majorant X T (fun t => |X.z t|) := by
  refine ⟨?_, fun t ht => le_mul_of_one_le_left (abs_nonneg _) (h.lower _ ht)⟩
  have hc : ContinuousOn X.z (Ico 0 T) :=
    fun _ ht => (h.dz _ ht).continuousWithinAt.mono Ico_subset_Ici_self
  exact hc.abs

private theorem oscillator_cross (h : X.Valid T) (ht : t ∈ Ico 0 T) (n : ℕ) :
    |2 * (X.p n t * (freq n ^ 2 * X.q n t))| ≤ freq n * X.D n t := by
  have hc := h.c_pos ht
  have hf := freq_pos n
  have ha := sq_nonneg (X.p n t + √(X.c t) * freq n * X.q n t)
  have hb := sq_nonneg (X.p n t - √(X.c t) * freq n * X.q n t)
  rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt hc.le] at ha
  rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt hc.le] at hb
  rw [abs_le,Flow.D, ← mul_div_assoc, ← neg_div]
  constructor
  · rw [div_le_iff₀ (by positivity),Flow.y]
    linarith only [mul_nonneg hf.le ha]
  · rw [le_div_iff₀ (by positivity),Flow.y]
    linarith only [mul_nonneg hf.le hb]

private theorem speed_damped (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hs : s ∈ Ico 0 T) (ht : t ∈ Ico 0 T) (hst : s ≤ t) :
    let X := Flow.physical T u
    let d := Majorant.damp (fun t => |X.z t|)
    |X.z t| * d t ^ 2 ≤ √X.C * Z (1/4) u s * d s ^ 2 := by
  let X := Flow.physical T u
  let d := Majorant.damp (fun t => |X.z t|)
  have hv : X.Valid T := valid hu hT
  have hz := (stiffness_derivative_sum hu ht).mul_right (d t ^ 2)
  have h₁ := ((critical_sum hu hs).mul_left √X.C).mul_right (d s ^ 2)
  have hk (n : ℕ) :
      |2 * (X.p n t * (freq n ^ 2 * X.q n t)) * d t ^ 2| ≤
        √X.C * (freq n * X.e n s) * d s ^ 2 := by
    have hd : |d t ^ 2| = d t ^ 2 := abs_of_nonneg (sq_nonneg _)
    rw [abs_mul, hd]
    have he := mul_le_mul_of_nonneg_right (oscillator_cross hv ht n) (sq_nonneg (d t))
    have hD := ((majorant_speed hv).action_damped hv n hs ht hst).trans
      (mul_le_mul_of_nonneg_right (hv.D_comparison n hs).2 (sq_nonneg _))
    change X.D n t * d t ^ 2 ≤ √X.C * X.e n s * d s ^ 2 at hD
    rw [mul_assoc (freq n)] at he
    exact (he.trans (mul_le_mul_of_nonneg_left hD (freq_pos n).le)).trans_eq (by ring)
  change |X.z t| * d t ^ 2 ≤ √X.C * Z (1/4) u s * d s ^ 2
  rw [← abs_of_nonneg (sq_nonneg (d t)), ← abs_mul, abs_le]
  exact ⟨hasSum_le (fun n => (abs_le.mp (hk n)).1) h₁.neg hz,
    hasSum_le (fun n => (abs_le.mp (hk n)).2) hz h₁⟩

/-- The time integral of the absolute coefficient derivative diverges,
and the first spectral moment is large at every time. -/
theorem critical_lifespan (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hb : unbounded T u) :
    Tendsto (fun t => ∫ v in (0:ℝ)..t, |stiffness' T u v|) (𝓝[<] T) atTop ∧
    ∀ t ∈ Ico 0 T, 2 ≤ √(√(1 + 2 * doubledEnergy u 0)) * (T-t) * Z (1/4) u t := by
  let X := Flow.physical T u
  let w := fun t => |X.z t|
  let d := Majorant.damp w
  have hv : X.Valid T := valid hu hT
  have hw : Majorant X T w := majorant_speed hv
  refine ⟨hw.length_diverges hv hb,?_⟩
  intro s hs
  let B := √X.C * Z (1/4) u s * d s ^ 2
  have hsub : Ico s T ⊆ Ico 0 T := fun _ ht => ⟨hs.1.trans ht.1,ht.2⟩
  have he : Tendsto (fun t => d t ^ 2) (𝓝[<] T) (𝓝 0) := by
    simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using (hw.damp_zero hv hb).pow 2
  have hd (t : ℝ) (ht : t ∈ Ico s T) :
      HasDerivWithinAt (fun t => 2 * d t ^ 2) (-(w t * d t ^ 2)) (Ici 0) t := by
    apply (((hw.damp_deriv (hsub ht)).fun_pow 2).const_mul 2).congr_deriv
    unfold d
    push_cast
    ring
  have hle := Majorant.remaining (a := 2) (w := w) (B := B) hs he hd
    (fun _ ht => speed_damped hu hT hs (hsub ht) ht.1)
  change 2 ≤ √X.C * (T-s) * Z (1/4) u s
  apply (mul_le_mul_iff_of_pos_right (pow_pos (show 0 < d s from exp_pos _) 2)).mp
  unfold B at hle
  linarith only [hle]

#print axioms smooth_Z_sum
#print axioms stiffness_derivative_sum
#print axioms critical_lifespan

end Kirchhoff.Sharp
