module

public import Kirchhoff.Sharp.AsymptoticPrefixBase
public import Kirchhoff.Sharp.AsymptoticPrefixPairBounds

@[expose] public section

/-!
# A finite energy with triangular corrections

The boundary error is the omitted strain multiplied by a finite
weighted sum. The remaining double sum is bounded by a universal
constant times the cube of the half-frequency moment.
-/

noncomputable section
namespace Kirchhoff.Sharp.Prefix

open Real Set Filter Finset Necessary

variable {T t U : ℝ} {X : Flow}

def row (X : Flow) (j : ℕ) (t : ℝ) :=
  base X j t + ∑ i ∈ range j, pair X i j t

def rowErr (X : Flow) (j : ℕ) (t : ℝ) :=
  diagonal X j t + ∑ i ∈ range j, (mismatch X i j t + residual X i j t)

def totalFlux (X : Flow) (N : ℕ) (t : ℝ) := ∑ i ∈ range N, flux X i t

def W (X : Flow) (N : ℕ) (t : ℝ) := ∑ j ∈ range N, row X j t

def velocityW (X : Flow) (N : ℕ) (t : ℝ) :=
  (∑ j ∈ range N, rowErr X j t) - totalFlux X N t * gap X N t

theorem row_deriv (h : X.Valid T) (ht : t ∈ Ico 0 T) (j : ℕ) :
    HasDerivWithinAt (row X j)
      (rowErr X j t + totalFlux X j t * s X j t - flux X j t * gap X (j+1) t)
      (Ici 0) t := by
  have hs := HasDerivWithinAt.fun_sum (u := range j) fun i _ => pair_deriv h ht i j
  apply ((base_deriv h ht j).fun_add hs).congr_deriv
  have he := sum_congr (s₁ := range j) rfl (fun i _ => pair_identity X i j t)
  simp only [sum_sub_distrib, ← mul_sum, ← sum_mul] at he
  simp only [baseSlope,rowErr,totalFlux,dc,flux,sum_add_distrib, ← mul_sum]
  linarith only [he]

theorem W_deriv (h : X.Valid T) (ht : t ∈ Ico 0 T) (N : ℕ) :
    HasDerivWithinAt (W X N) (velocityW X N t) (Ici 0) t := by
  induction N with
  | zero =>
    simp only [velocityW,totalFlux,sum_range_zero,zero_mul,sub_zero]
    exact hasDerivWithinAt_const ..
  | succ N ih =>
    have hw : W X (N+1) = fun t => W X N t + row X N t :=
      funext fun t => sum_range_succ (fun j => row X j t) N
    rw [hw]
    apply (ih.fun_add (row_deriv h ht N)).congr_deriv
    have hh : gap X N t = gap X (N+1) t + s X N t := by
      rw [gap,gap,c_succ]
      ring
    unfold velocityW totalFlux
    rw [sum_range_succ,sum_range_succ (fun i => flux X i t),hh]
    ring

theorem totalFlux_le (h : X.Valid T) (ht : t ∈ Ico 0 T) (N : ℕ) :
    |totalFlux X N t| ≤ X.M2 t := by
  have hm := h.mass t ht
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _ => flux_le X i t).trans ?_)
  exact (hm.summable.sum_le_tsum _ fun n _ =>
    mul_nonneg (sq_nonneg _) (X.e_nonneg n t)).trans_eq hm.tsum_eq

theorem Control.rowErr_le (h : Control X t U) (j : ℕ) :
    |rowErr X j t| ≤ 16 * U ^ 2 * (w j * X.e j t) := by
  have hu := h.nonneg
  have hw := mul_nonneg (w_pos j).le (X.e_nonneg j t)
  have hh : |∑ i ∈ range j, (mismatch X i j t + residual X i j t)| ≤
      15 * U * moment X j t * (w j * X.e j t) := by
    rw [moment,mul_sum,sum_mul]
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi => h.joint_le (mem_range.mp hi).le)
  refine (abs_add_le ..).trans ((add_le_add (h.diagonal_le j) hh).trans ?_)
  have h₁ := mul_le_mul_of_nonneg_right (h.term_le j) (mul_nonneg hu hw)
  have h₂ := mul_le_mul_of_nonneg_right (h.moment_le j) (mul_nonneg hu hw)
  linarith only [h₁,h₂]

theorem Control.velocity_le (hk : Control X t U) (h : X.Valid T)
    (ht : t ∈ Ico 0 T) (N : ℕ) :
    |velocityW X N t| ≤ 16 * U^3 + X.M2 t * gap X N t := by
  apply (abs_sub ..).trans
  refine add_le_add ?_ ?_
  · have hi := mul_le_mul_of_nonneg_left (hk.moment_le N)
      (by positivity : 0 ≤ 16 * U^2)
    rw [moment,mul_sum] at hi
    exact (abs_sum_le_sum_abs ..).trans
      (((sum_le_sum fun j _ => hk.rowErr_le j).trans hi).trans_eq (by ring))
  rw [abs_mul,abs_of_nonneg (hk.gap_nonneg N)]
  exact mul_le_mul_of_nonneg_right (totalFlux_le h ht N) (hk.gap_nonneg N)

#print axioms W_deriv
#print axioms Control.velocity_le

end Kirchhoff.Sharp.Prefix
