module

public import Kirchhoff.Sharp.AsymptoticHalfMoment
public import Kirchhoff.Sharp.WeakTraceCutODE

@[expose] public section

/-!
# Lower-frequency coefficients and the half-frequency moment

At frequency i use the strain strictly below i. Its derivative and
the product of frequency with the omitted strain are both controlled
by the half-frequency moment times the square root of the frequency.
Only finite sums are differentiated.

The use of lower frequencies in the coefficients of a modified energy
is related to R. Martinez, arXiv:2501.06384v1, Sections 2 and 3. The
finite prefix variables come from the terminal truncations in this project.
-/

noncomputable section
namespace Kirchhoff.Sharp.Prefix

open Real Set Filter Finset Necessary
open scoped Topology

variable {T t U : ℝ} {X : Flow} {i j : ℕ}

def w (i : ℕ) := √(freq i)
def s (X : Flow) (i : ℕ) (t : ℝ) := Truncation.x X t i ^ 2
def b (X : Flow) (i : ℕ) (t : ℝ) := 2 * Truncation.x X t i * X.p i t
def z (X : Flow) (i : ℕ) (t : ℝ) := freq i * b X i t
def c (X : Flow) (i : ℕ) (t : ℝ) := 1 + Truncation.S i (Truncation.x X t)
def dc (X : Flow) (i : ℕ) (t : ℝ) := ∑ n ∈ range i, z X n t
def gap (X : Flow) (i : ℕ) (t : ℝ) := X.c t - c X i t
def root (X : Flow) (i : ℕ) (t : ℝ) := √(c X i t)

def g (X : Flow) (j i : ℕ) (t : ℝ) := X.p i t ^ 2 / c X j t
def a (X : Flow) (j i : ℕ) (t : ℝ) := g X j i t - s X i t
def y (X : Flow) (j i : ℕ) (t : ℝ) := g X j i t + s X i t

def moment (X : Flow) (N : ℕ) (t : ℝ) := ∑ n ∈ range N, w n * X.e n t

theorem w_pos (i : ℕ) : 0 < w i := Real.sqrt_pos_of_pos (freq_pos i)

theorem w_sq (i : ℕ) : w i ^ 2 = freq i := Real.sq_sqrt (freq_pos i).le

theorem w_ge (i : ℕ) : 1 ≤ w i := by
  simpa only [w,Real.sqrt_one] using Real.sqrt_le_sqrt
    (show 1 ≤ freq i from le_add_of_nonneg_left (Nat.cast_nonneg i))

theorem w_mul (i : ℕ) : w i * w i = freq i := by rw [← sq,w_sq]

theorem freq_mono (hij : i ≤ j) : freq i ≤ freq j :=
  add_le_add (Nat.cast_le.mpr hij) le_rfl

theorem w_mono (hij : i ≤ j) : w i ≤ w j := Real.sqrt_le_sqrt (freq_mono hij)

theorem s_nonneg (X : Flow) (i : ℕ) (t : ℝ) : 0 ≤ s X i t := sq_nonneg _

theorem e_eq (X : Flow) (i : ℕ) (t : ℝ) : X.e i t = X.p i t ^ 2 + s X i t := by
  rw [Flow.e,s,Truncation.x,mul_pow]

theorem s_le (X : Flow) (i : ℕ) (t : ℝ) : s X i t ≤ X.e i t := by
  rw [e_eq]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem abs_b (X : Flow) (i : ℕ) (t : ℝ) : |b X i t| ≤ X.e i t := by
  rw [abs_le,b,e_eq,s]
  constructor <;> linarith only [sq_nonneg (Truncation.x X t i + X.p i t),
    sq_nonneg (Truncation.x X t i - X.p i t)]

theorem abs_z (X : Flow) (i : ℕ) (t : ℝ) : |z X i t| ≤ freq i * X.e i t := by
  rw [z,abs_mul,abs_of_pos (freq_pos i)]
  exact mul_le_mul_of_nonneg_left (abs_b ..) (freq_pos _).le

theorem c_ge (X : Flow) (i : ℕ) (t : ℝ) : 1 ≤ c X i t :=
  le_add_of_nonneg_right (Truncation.S_nonneg ..)

theorem c_pos (X : Flow) (i : ℕ) (t : ℝ) : 0 < c X i t :=
  zero_lt_one.trans_le (c_ge ..)

theorem root_ge (X : Flow) (i : ℕ) (t : ℝ) : 1 ≤ root X i t := by
  simpa only [root,Real.sqrt_one] using Real.sqrt_le_sqrt (c_ge X i t)

theorem root_pos (X : Flow) (i : ℕ) (t : ℝ) : 0 < root X i t :=
  zero_lt_one.trans_le (root_ge ..)

theorem root_sq (X : Flow) (i : ℕ) (t : ℝ) : root X i t ^ 2 = c X i t :=
  Real.sq_sqrt (c_pos ..).le

theorem c_succ (X : Flow) (i : ℕ) (t : ℝ) : c X (i+1) t = c X i t + s X i t := by
  rw [c,c,Truncation.S,Truncation.S,sum_range_succ,s,add_assoc]

theorem c_mono (X : Flow) (t : ℝ) : Monotone (fun i => c X i t) :=
  monotone_nat_of_le_succ fun i => (le_add_of_nonneg_right (s_nonneg X i t)).trans_eq
    (c_succ X i t).symm

theorem g_nonneg (X : Flow) (j i : ℕ) (t : ℝ) : 0 ≤ g X j i t :=
  div_nonneg (sq_nonneg _) (c_pos ..).le

theorem g_le (X : Flow) (j i : ℕ) (t : ℝ) : g X j i t ≤ X.p i t ^ 2 :=
  div_le_self (sq_nonneg _) (c_ge ..)

theorem abs_a (X : Flow) (j i : ℕ) (t : ℝ) : |a X j i t| ≤ X.e i t := by
  rw [a,abs_le,e_eq]
  constructor <;> linarith only [g_nonneg X j i t,g_le X j i t,s_nonneg X i t,sq_nonneg (X.p i t)]

theorem abs_y (X : Flow) (j i : ℕ) (t : ℝ) : |y X j i t| ≤ X.e i t := by
  rw [y,abs_of_nonneg (add_nonneg (g_nonneg ..) (s_nonneg ..)),e_eq]
  exact add_le_add (g_le ..) le_rfl

theorem moment_nonneg (X : Flow) (N : ℕ) (t : ℝ) : 0 ≤ moment X N t :=
  sum_nonneg fun n _ => mul_nonneg (w_pos n).le (X.e_nonneg n t)

structure Control (X : Flow) (t U : ℝ) : Prop where
  strain : HasSum (fun i => s X i t) (X.c t - 1)
  weighted : HasSum (fun i => w i * X.e i t) U

theorem control {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ} (hu : SmoothSolution u T u₀ u₁)
    (ht : t ∈ Ico 0 T) : Control (Flow.physical T u) t (Z (1/8) u t) := by
  refine ⟨strain_hasSum hu t ht,?_⟩
  simpa only [w,Real.sqrt_eq_rpow] using Quartic.half_sum hu ht

namespace Control

theorem nonneg (h : Control X t U) : 0 ≤ U :=
  (tsum_nonneg fun n => mul_nonneg (w_pos n).le (X.e_nonneg n t)).trans_eq h.weighted.tsum_eq

theorem moment_le (h : Control X t U) (i : ℕ) : moment X i t ≤ U :=
  (h.weighted.summable.sum_le_tsum (range i)
    (fun n _ => mul_nonneg (w_pos n).le (X.e_nonneg n t))).trans_eq h.weighted.tsum_eq

theorem term_le (h : Control X t U) (i : ℕ) : w i * X.e i t ≤ U :=
  (h.weighted.summable.le_tsum i
    (fun n _ => mul_nonneg (w_pos n).le (X.e_nonneg n t))).trans_eq h.weighted.tsum_eq

theorem gap_nonneg (h : Control X t U) (i : ℕ) : 0 ≤ gap X i t := by
  have hh := (h.strain.summable.sum_le_tsum (range i)
    (fun n _ => s_nonneg X n t)).trans_eq h.strain.tsum_eq
  change 0 ≤ X.c t - (1 + ∑ n ∈ range i, s X n t)
  linarith only [hh]

theorem c_le (h : Control X t U) (i : ℕ) : c X i t ≤ X.c t :=
  sub_nonneg.mp (h.gap_nonneg i)

theorem gap_le (h : Control X t U) (i : ℕ) : w i * gap X i t ≤ U := by
  let f (n : ℕ) := if n ∈ range i then s X n t else 0
  have hf : HasSum f (∑ n ∈ range i, s X n t) := by
    rw [show (∑ n ∈ range i, s X n t) = ∑ n ∈ range i, f n from
      sum_congr rfl (fun _ hn => (ite_eq_left hn).symm)]
    exact hasSum_sum_of_ne_finset_zero fun _ hn => ite_eq_right hn
  have hg := (h.strain.sub hf).mul_left (w i)
  have he : gap X i t = X.c t - 1 - (∑ n ∈ range i, s X n t) :=
    sub_add_eq_sub_sub ..
  rw [he]
  refine hasSum_le (fun n => ?_) hg h.weighted
  change w i * (s X n t - f n) ≤ w n * X.e n t
  by_cases hn : n ∈ range i
  · rw [show f n = s X n t from ite_eq_left hn,sub_self,mul_zero]
    exact mul_nonneg (w_pos n).le (X.e_nonneg n t)
  rw [show f n = 0 from ite_eq_right hn,sub_zero]
  exact mul_le_mul (w_mono (not_lt.mp (mt mem_range.mpr hn))) (s_le ..)
    (s_nonneg ..) (w_pos _).le

theorem abs_dc (h : Control X t U) (j : ℕ) : |dc X j t| ≤ w j * U := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.moment_le j) (w_pos j).le)
  rw [moment,mul_sum]
  apply (abs_sum_le_sum_abs ..).trans
  refine sum_le_sum fun i hi => (abs_z X i t).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (X.e_nonneg i t)
  exact (w_mul i).symm.le.trans
    (mul_le_mul_of_nonneg_right (w_mono (mem_range.mp hi).le) (w_pos i).le)

theorem freq_gap (h : Control X t U) (hij : i ≤ j) :
    freq i * gap X j t ≤ w j * U := by
  have hg := mul_le_mul_of_nonneg_left (h.gap_le j) (w_pos j).le
  rw [← mul_assoc,w_mul] at hg
  exact (mul_le_mul_of_nonneg_right (freq_mono hij) (h.gap_nonneg j)).trans hg

end Control

#print axioms control
#print axioms Control.gap_le
#print axioms Control.abs_dc

end Kirchhoff.Sharp.Prefix
