module

public import Kirchhoff.Sharp.AsymptoticPrefixTight

@[expose] public section

/-!
# Simultaneous finite approximation on compact time intervals

Both truncation errors are controlled by a continuous quantity on
each compact subinterval. This makes it possible to differentiate
one finite sum throughout the interval with no appeal to uniform
convergence of any differentiated series.
-/

noncomputable section
namespace Kirchhoff.Sharp.Prefix

open Real Set Filter Finset Necessary
open scoped Topology

variable {X : Flow} {T r t U B : ℝ}

theorem freq_le_sq (n : ℕ) : freq n ≤ freq n ^ 2 := by
  rw [sq]
  exact le_mul_of_one_le_right (freq_pos n).le
    (le_add_of_nonneg_left (Nat.cast_nonneg n))

theorem Control.le_mass (hk : Control X t U) (h : X.Valid T) (ht : t ∈ Ico 0 T) :
    U ≤ X.M2 t := by
  refine hasSum_le (fun n => ?_) hk.weighted (h.mass t ht)
  have hw := (le_mul_of_one_le_right (w_pos n).le (w_ge n)).trans_eq (w_mul n)
  exact mul_le_mul_of_nonneg_right (hw.trans (freq_le_sq n)) (X.e_nonneg n t)

theorem Control.omitted (hk : Control X t U) (h : X.Valid T) (ht : t ∈ Ico 0 T) (N : ℕ) :
    w N * (U - moment X N t) ≤ X.M2 t := by
  let f (n : ℕ) := if n ∈ range N then w n * X.e n t else 0
  have hf : HasSum f (moment X N t) := by
    rw [show moment X N t = ∑ n ∈ range N, f n from
      sum_congr rfl (fun _ hn => (ite_eq_left hn).symm)]
    exact hasSum_sum_of_ne_finset_zero fun _ hn => ite_eq_right hn
  refine hasSum_le (fun n => ?_) ((hk.weighted.sub hf).mul_left (w N)) (h.mass t ht)
  change w N * (w n * X.e n t - f n) ≤ freq n ^ 2 * X.e n t
  by_cases hn : n ∈ range N
  · rw [show f n = w n * X.e n t from ite_eq_left hn,sub_self,mul_zero]
    exact mul_nonneg (sq_nonneg _) (X.e_nonneg n t)
  rw [show f n = 0 from ite_eq_right hn,sub_zero, ← mul_assoc]
  have hw := (mul_le_mul_of_nonneg_right
    (w_mono (not_lt.mp (mt mem_range.mpr hn))) (w_pos n).le).trans_eq (w_mul n)
  exact mul_le_mul_of_nonneg_right (hw.trans (freq_le_sq n)) (X.e_nonneg n t)

theorem compact_cut (h : X.Valid T) (hr : 0 ≤ r) (ht : t < T) :
    ∃ N : ℕ, ∀ v ∈ Icc r t, ∀ U, Control X v U →
      U ≤ moment X N v + 1 ∧ X.M2 v * gap X N v ≤ 1 := by
  have hsub : Icc r t ⊆ Ico 0 T := fun _ hv => ⟨hr.trans hv.1,hv.2.trans_lt ht⟩
  obtain ⟨R,hR⟩ := isCompact_Icc.bddAbove_image (h.cont.mono hsub)
  obtain ⟨N,hN⟩ := exists_nat_gt ((1 + R^2)^2)
  have hn : 1 + R^2 ≤ w N := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (w_pos N).le
    rw [w_sq]
    exact hN.le.trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨N,?_⟩
  intro v hv U hk
  have hv' := hsub hv
  have hm : X.M2 v ≤ R := hR (mem_image_of_mem _ hv)
  have hm' := h.nonneg hv'
  constructor
  · have hi := (hk.omitted h hv' N).trans (hm.trans
      ((show R ≤ 1 + R^2 by nlinarith only [sq_nonneg (R-1)]).trans hn))
    have hh := (mul_le_mul_iff_of_pos_left (w_pos N)).mp (hi.trans_eq (mul_one _).symm)
    linarith only [hh]
  apply (mul_le_mul_iff_of_pos_left (w_pos N)).mp
  rw [mul_one,mul_left_comm]
  have hs := mul_le_mul_of_nonneg_left ((hk.gap_le N).trans (hk.le_mass h hv')) hm'
  rw [← sq] at hs
  exact (hs.trans (pow_le_pow_left₀ hm' hm 2)).trans
    ((le_add_of_nonneg_left zero_le_one).trans hn)

def A (X : Flow) := X.C + 3 * X.E
def K (X : Flow) := 1 + 16 * (2 * √X.C)^3
def V (X : Flow) (B : ℝ) (N : ℕ) (t : ℝ) := 1 + (B + W X N t)

theorem V_deriv (h : X.Valid T) (ht : t ∈ Ico 0 T) (B : ℝ) (N : ℕ) :
    HasDerivWithinAt (V X B N) (velocityW X N t) (Ici 0) t :=
  ((W_deriv h ht N).const_add B).const_add 1

theorem V_bounds (h : X.Valid T) (ht : t ∈ Ico 0 T) (hk : Control X t U) (N : ℕ)
    (hl : moment X N t ≤ 2 * √X.C * (B + W X N t))
    (hm : U ≤ moment X N t + 1) (hg : X.M2 t * gap X N t ≤ 1) :
    1 ≤ V X B N t ∧ U ≤ 2 * √X.C * V X B N t ∧
    V X B N t ≤ 1 + B + A X * U ∧
    |velocityW X N t| ≤ K X * V X B N t ^ 3 := by
  have hS : 1 ≤ √X.C := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h.C_ge
  have hS' := zero_lt_one.trans_le hS
  have hn : 0 ≤ B + W X N t := nonneg_of_mul_nonneg_right ((moment_nonneg ..).trans hl)
    (mul_pos (by norm_num : (0:ℝ) < 2) hS')
  have hv : 1 ≤ V X B N t := le_add_of_nonneg_right hn
  have hu : U ≤ 2 * √X.C * V X B N t := by unfold V; linarith only [hS,hl,hm]
  refine ⟨hv,hu,?_,?_⟩
  · unfold V A
    linarith only [W_upper h ht hk N]
  have hs := pow_le_pow_left₀ hk.nonneg hu 3
  rw [mul_pow] at hs
  unfold K
  linarith only [hs,hg,hk.velocity_le h ht N,one_le_pow₀ (n := 3) hv]

#print axioms compact_cut
#print axioms V_bounds

end Kirchhoff.Sharp.Prefix
