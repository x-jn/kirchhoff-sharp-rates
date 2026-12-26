module

public import Kirchhoff.Cascade.WeightedProfiles

@[expose] public section

/-!
# The displacement bound on both complete marked charts

The inverse bound uses all retained slots, including the external pair.
The absorption argument only needs bounds on the measured displacements.
The finite-dimensional argument extends Jianuo Xu, Gevrey/JointTerminalLinear,
ce2beb3e420baa4b9fc26f1520cacfe27ef0c743 (CC BY 4.0).
-/

noncomputable section
namespace Kirchhoff.Gevrey.ReturnCompare

open Cascade Cascade.UniformInverse

variable {J : Type*} [Fintype J]

theorem gap_bound {A : Operator J} {E : Space J ≃L[ℝ] Space J}
    {μ : ℝ} {u s : J → ℝ} (hμ : 0 < μ) (hg : Profile.Gap μ u s)
    (hd : ∀ x, A (E x) = E (Profile.diagonal u s x)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ‖x‖ ≤ C * ‖x - A x‖ := by
  have nofixed (x : Space J) (hx : A x = x) : x = 0 := by
    obtain ⟨v,rfl⟩ := E.surjective x
    rw [hd] at hx
    suffices v = 0 by rw [this,map_zero]
    funext j
    have hj : (u j * (v j).1, s j * (v j).2) = v j := congrFun (E.injective hx) j
    have hu : u j ≠ 1 := by
      have h := (Real.one_lt_exp_iff.mpr hμ).trans_le (hg j).1
      rintro h'
      simp [h'] at h
    have hs : s j ≠ 1 := by
      have h := (hg j).2.trans_lt (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hμ))
      rintro h'
      simp [h'] at h
    apply Prod.ext
    · exact (mul_eq_zero.mp (show (u j - 1) * (v j).1 = 0 by
        rw [sub_mul, one_mul, sub_eq_zero]
        exact congrArg Prod.fst hj)).resolve_left (sub_ne_zero.mpr hu)
    · exact (mul_eq_zero.mp (show (s j - 1) * (v j).2 = 0 by
        rw [sub_mul, one_mul, sub_eq_zero]
        exact congrArg Prod.snd hj)).resolve_left (sub_ne_zero.mpr hs)
  let L := ContinuousLinearMap.id ℝ (Space J) - A
  have hi : Function.Injective L.toLinearMap := by
    intro x y hxy
    have he : L (x - y) = 0 := (map_sub _ x y).trans (sub_eq_zero.mpr hxy)
    exact sub_eq_zero.mp (nofixed _ (sub_eq_zero.mp (show x-y-A (x-y) = 0 from he)).symm)
  let F := (LinearEquiv.ofInjectiveEndo _ hi).toContinuousLinearEquiv
  refine ⟨‖F.symm.toContinuousLinearMap‖ + 1, by positivity, ?_⟩
  intro x
  calc
    ‖x‖ = ‖F.symm (F x)‖ := by rw [F.symm_apply_apply]
    _ ≤ ‖F.symm.toContinuousLinearMap‖ * ‖F x‖ := F.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ (‖F.symm.toContinuousLinearMap‖ + 1) * ‖F x‖ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
    _ = _ := rfl

/-- Absorb the linearization errors. The contribution of the old field
and the rounding error can be enlarged by a fixed factor R. -/
theorem absorb {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : V →L[ℝ] V} {M R D E : ℝ} (hM : 0 < M) {x y x' y' z : V}
    (hb : ∀ v, ‖v‖ ≤ M * ‖v - A v‖)
    (hd : D = ‖x-y‖ + R*E) (hx : ‖x'-x‖ ≤ E) (hy : ‖y'-y‖ ≤ E)
    (hf : ‖x'-y'-z‖ ≤ 1/(4*M) * D)
    (ha : ‖z - A (x-y)‖ ≤ 1/(4*M) * D) :
    D ≤ (4*M + 2*R) * E := by
  have he : ‖x-y-A (x-y)‖ ≤ E + E + (1/(4*M) * D + 1/(4*M) * D) := by
    rw [show x-y-A (x-y) = (x-x'+(y'-y)) + (x'-y'-z + (z-A (x-y))) by abel]
    rw [norm_sub_rev] at hx
    exact (norm_add_le ..).trans (add_le_add
      ((norm_add_le ..).trans (add_le_add hx hy)) ((norm_add_le ..).trans (add_le_add hf ha)))
  have h := (hb (x-y)).trans (mul_le_mul_of_nonneg_left he hM.le)
  have heq : M * (E + E + (1/(4*M) * D + 1/(4*M) * D)) = 2*M*E + D/2 := by
    field_simp
    ring
  rw [heq] at h
  linarith only [h,hd]

#print axioms gap_bound
#print axioms absorb

end Kirchhoff.Gevrey.ReturnCompare
