module

public import Kirchhoff.Sharp.AsymptoticPrefixFinite
public import Kirchhoff.Sharp.NecessaryDefectSplit

@[expose] public section

/-!
# Comparison of the finite energy with the half-frequency moment

No smallness of the conserved energy is used. An additive constant
covers any prescribed finite set, leaving an arbitrarily small
relative correction when the remaining energy is small.
-/

noncomputable section
namespace Kirchhoff.Sharp.Prefix

open Real Set Filter Finset Necessary
open scoped Topology

variable {X : Flow} {T t U D : ℝ}

theorem moment_mono (X : Flow) (t : ℝ) : Monotone (fun N => moment X N t) := by
  refine monotone_nat_of_le_succ fun N => ?_
  rw [moment,moment,sum_range_succ]
  exact le_add_of_nonneg_right (mul_nonneg (w_pos _).le (X.e_nonneg ..))

theorem sum_e_le (h : X.Valid T) (ht : t ∈ Ico 0 T) (F : Finset ℕ) :
    (∑ i ∈ F, X.e i t) ≤ X.E := by
  have he := h.energy t ht
  exact ((he.summable.sum_le_tsum F (fun i _ => X.e_nonneg i t)).trans_eq
    he.tsum_eq).trans (sub_le_self _ (by positivity))

theorem moment_initial (h : X.Valid T) (ht : t ∈ Ico 0 T) (N : ℕ) :
    moment X N t ≤ w N * X.E := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_e_le h ht (range N)) (w_pos N).le)
  rw [mul_sum]
  exact sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_right (w_mono (mem_range.mp hi).le) (X.e_nonneg ..)

theorem row_correction (X : Flow) (j : ℕ) (t : ℝ) :
    |row X j t - base X j t| ≤ 3 * moment X j t * X.e j t := by
  rw [row,add_sub_cancel_left,moment,mul_sum,sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
  exact (pair_le X i j t).trans_eq (by ring)

theorem W_upper (h : X.Valid T) (ht : t ∈ Ico 0 T) (hk : Control X t U) (N : ℕ) :
    W X N t ≤ (X.C + 3*X.E)*U := by
  have h₁ := mul_le_mul_of_nonneg_left (hk.moment_le N)
    (zero_le_one.trans h.C_ge)
  have h₂ := mul_le_mul_of_nonneg_left (sum_e_le h ht (range N))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hk.nonneg)
  rw [moment,mul_sum] at h₁
  rw [mul_sum] at h₂
  refine le_trans ?_ ((add_le_add h₁ h₂).trans_eq (by ring))
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hi := ((le_abs_self _).trans (row_correction X i t)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hk.moment_le i)
      (by norm_num : (0:ℝ) ≤ 3)) (X.e_nonneg ..))
  linarith only [hi,(base_bounds h ht hk i).2]

private theorem correction_small (h : X.Valid T) (hE : 0 < X.E)
    (hD : TailEnergyBound X T D) :
    ∃ B ≥ 0, ∀ᶠ t in 𝓝[<] T, ∀ N,
      (∑ j ∈ range N, base X j t) - W X N t ≤ B + 3 * moment X N t * D := by
  obtain ⟨F,hF⟩ := hD
  obtain ⟨R,hR⟩ := (F.finite_toSet.image w).bddAbove
  let A := 3 * (max R 0 * X.E)
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨A*X.E,mul_nonneg hA hE.le,?_⟩
  filter_upwards [hF,Ico_mem_nhdsLT h.positive] with t hsmall ht N
  let f (j : ℕ) := if j ∈ F then X.e j t else 0
  have hf : HasSum f (∑ j ∈ F, X.e j t) := by
    rw [show (∑ j ∈ F, X.e j t) = ∑ j ∈ F, f j from
      sum_congr rfl (fun _ hj => (ite_eq_left hj).symm)]
    exact hasSum_sum_of_ne_finset_zero fun _ hj => ite_eq_right hj
  have hv : 0 ≤ 3 * moment X N t :=
    mul_nonneg (by norm_num) (moment_nonneg ..)
  have he := h.energy t ht
  have hg := (he.mul_left A).add ((he.sub hf).mul_left (3*moment X N t))
  have hlo (j : ℕ) : 0 ≤ X.e j t - f j := by
    by_cases hj : j ∈ F
    · rw [show f j = X.e j t from ite_eq_left hj,sub_self]
    rw [show f j = 0 from ite_eq_right hj,sub_zero]
    exact X.e_nonneg ..
  have hsum := hg.summable.sum_le_tsum (range N) (fun j _ =>
    add_nonneg (mul_nonneg hA (X.e_nonneg j t)) (mul_nonneg hv (hlo j)))
  have h₀ := mul_le_mul_of_nonneg_left
    (sub_le_self X.E (by positivity : 0 ≤ (X.c t - 1)^2/2)) hA
  refine le_trans ?_ ((hsum.trans_eq hg.tsum_eq).trans
    (add_le_add h₀ (mul_le_mul_of_nonneg_left hsmall hv)))
  rw [W, ← sum_sub_distrib]
  refine sum_le_sum fun j hj => ?_
  change base X j t - row X j t ≤ A * X.e j t + 3 * moment X N t * (X.e j t - f j)
  have hi := (neg_le_abs _).trans (row_correction X j t)
  rw [neg_sub] at hi
  apply hi.trans
  by_cases hj' : j ∈ F
  · have hr : w j ≤ R := hR (mem_image_of_mem _ hj')
    have hk : moment X j t ≤ max R 0 * X.E := (moment_initial h ht j).trans
      (mul_le_mul_of_nonneg_right (hr.trans (le_max_left ..)) hE.le)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk
      (by norm_num : (0:ℝ) ≤ 3)) (X.e_nonneg ..)).trans
        (le_add_of_nonneg_right (mul_nonneg hv (hlo j)))
  rw [show f j = 0 from ite_eq_right hj',sub_zero]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (moment_mono X t (mem_range.mp hj).le) (by norm_num : (0:ℝ) ≤ 3))
      (X.e_nonneg ..)).trans (le_add_of_nonneg_left (mul_nonneg hA (X.e_nonneg ..)))

theorem W_lower (h : X.Valid T) (hE : 0 < X.E)
    (hD : ∀ D > 0, TailEnergyBound X T D) :
    ∃ B ≥ 0, ∀ᶠ t in 𝓝[<] T, ∀ U, Control X t U → ∀ N,
      moment X N t ≤ 2 * √X.C * (B + W X N t) := by
  have hC := Real.sqrt_pos_of_pos (zero_lt_one.trans_le h.C_ge)
  let D := 1/(6*√X.C)
  have hd : 0 < D := by unfold D; positivity
  have hd' : 6*√X.C*D = 1 := by unfold D; field_simp
  obtain ⟨B,hB,hcmp⟩ := correction_small h hE (hD D hd)
  refine ⟨B,hB,?_⟩
  filter_upwards [hcmp,Ico_mem_nhdsLT h.positive] with t ht' ht U hk N
  have hi : moment X N t ≤ √X.C * (∑ i ∈ range N, base X i t) := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => (base_bounds h ht hk i).1
  have he := congrArg (fun x => x * moment X N t) hd'
  linarith only [he,hi,mul_le_mul_of_nonneg_left (ht' N) hC.le]

#print axioms W_upper
#print axioms W_lower

end Kirchhoff.Sharp.Prefix
