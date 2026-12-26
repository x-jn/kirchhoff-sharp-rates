module

public import Kirchhoff.Sharp.WeakTrace

@[expose] public section

/-!
# Backwards control by a uniform terminal bound

For a nonnegative function with slope bounded in modulus by its square,
the reciprocal of one plus the function is 1-Lipschitz. This estimate
extends to a one-sided limit without differentiating at the endpoint.
-/

noncomputable section
namespace Kirchhoff.Sharp.Truncation

open Real Set Filter
open scoped Topology

variable {T t A K : ℝ} {f g : ℝ → ℝ}

theorem backward_bound (hf : ∀ r ∈ Ico 0 T, 0 ≤ f r)
    (hd : ∀ r ∈ Ico 0 T, HasDerivWithinAt f (g r) (Ici 0) r)
    (hg : ∀ r ∈ Ico 0 T, |g r| ≤ f r ^ 2)
    (hl : Tendsto f (𝓝[<] T) (𝓝 A)) (hK : A ≤ K)
    (ht : t ∈ Ico 0 T) (hdist : T-t ≤ 1/(2*(1+K))) :
    f t ≤ 2*(1+K) := by
  have hA : 0 ≤ A := ge_of_tendsto hl (eventually_mem_set.mpr (Ico_mem_nhdsLT
    (ht.1.trans_lt ht.2)) |>.mono hf)
  have hK₀ : 0 < 1+K := by linarith only [hK,hA]
  let w := fun r => (1+f r)⁻¹
  let w' := fun r => -g r / (1+f r)^2
  have hw (r : ℝ) (hr : r ∈ Ico 0 T) : HasDerivWithinAt w (w' r) (Ico 0 T) r :=
    (((hd _ hr).const_add 1).inv (by dsimp; linarith only [hf r hr])).mono Ico_subset_Ici_self
  have hb (r : ℝ) (hr : r ∈ Ico 0 T) : ‖w' r‖ ≤ 1 := by
    have hpos : 0 < 1+f r := by linarith only [hf r hr]
    unfold w'
    rw [Real.norm_eq_abs,abs_div,abs_neg,abs_of_nonneg (sq_nonneg (1+f r)),
      div_le_iff₀ (by positivity), one_mul]
    linarith only [hg r hr,hf r hr]
  have hlim : Tendsto (fun r => w r - w t) (𝓝[<] T) (𝓝 ((1+A)⁻¹ - w t)) :=
    ((hl.const_add 1).inv₀ (by positivity)).sub_const _
  have hi : Tendsto (fun r => r) (𝓝[<] T) (𝓝 T) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hdiff : (1+A)⁻¹ - w t ≤ T-t := by
    refine le_of_tendsto_of_tendsto hlim (hi.sub_const t) ?_
    filter_upwards [Ico_mem_nhdsLT ht.2] with r hr
    have hr' : r ∈ Ico 0 T := ⟨ht.1.trans hr.1, hr.2⟩
    have hle := (convex_Ico (𝕜 := ℝ) 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le hw hb ht hr'
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hr.1),one_mul] at hle
    exact (le_abs_self _).trans hle
  have hest := one_div_le_one_div_of_le (by positivity : 0 < 1+A) (add_le_add_right hK 1)
  have heq : 1/(1+K) = 2 * (1/(2*(1+K))) := by field_simp
  have ht₀ : 0 < 1+f t := by linarith only [hf _ ht]
  have hres : 1/(2*(1+K)) ≤ 1/(1+f t) := by
    unfold w at hdiff
    rw [← one_div,← one_div] at hdiff
    linarith only [hest,hdiff,hdist,heq]
  have hres' := (div_le_div_iff₀ (by positivity : 0 < 2*(1+K)) ht₀).mp hres
  linarith only [hres']

end Kirchhoff.Sharp.Truncation

#print axioms Kirchhoff.Sharp.Truncation.backward_bound
