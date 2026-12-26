module

public import Kirchhoff.Sharp.DriftRows
public import Kirchhoff.Gevrey.ScaleTol

@[expose] public section

/-!
# The local drift budget on the rounded clock

The cost is proportional to the duration weight at the beginning of the
block. No estimate for the sum of variations over the whole trajectory
is needed.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Drift

open Cascade Filter
open Scale (H tol eps)

variable {a : ℝ} {L : Shift} {J : ℕ} {w : ℕ → ℕ}

theorem generation_cost (ha : 1 < a) (hL : L.Square a) (hg : 1 < a * L.d)
    (hJ : 1 ≤ J) (g P : ℕ) :
    (∑ j ∈ Finset.Icc g (g + P), H a L J j * tol a J j) ≤
      (2 * ((P : ℝ) + 1)) * ((J : ℝ) ^ 2 * eps J) * L.w g := by
  have he := Scale.eps_pos J
  calc
    _ ≤ ∑ _j ∈ Finset.Icc g (g + P), 2 * ((J : ℝ) ^ 2 * eps J) * L.w g := by
      refine Finset.sum_le_sum fun j hj => ?_
      exact (Scale.H_tol_weight ha hL hg hJ j).trans
        (mul_le_mul_of_nonneg_left (L.decreasing (Finset.mem_Icc.mp hj).1) (by positivity))
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc,
        show g + P + 1 - g = P + 1 by omega, Nat.cast_add, Nat.cast_one]
      ring

theorem edge_cost (ha : 1 < a) (hL : L.Square a) (hg : 1 < a * L.d)
    (hJ : 1 ≤ J) (m : ℕ)
    (hn : (Trial.length w m : ℝ) ≤ (3 + 4*a) * H a L J (m/4)) :
    (Trial.length w m : ℝ) * tol a J (m/4) ≤
      ((3 + 4*a) * 2) * ((J : ℝ) ^ 2 * eps J) * L.w (m/4) := by
  have ha' := zero_lt_one.trans ha
  apply (mul_le_mul_of_nonneg_right hn (Scale.tol_pos ha' J _).le).trans
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left (Scale.H_tol_weight ha hL hg hJ (m/4))
    (by positivity : 0 ≤ 3 + 4*a)).trans_eq
  unfold FarSum.profile
  ring

theorem eventually_edge_cost (ha : 1 < a) (hL : L.Square a) (hg : 1 < a * L.d) :
    ∀ᶠ J : ℕ in atTop, ∀ (w : ℕ → ℕ) (m : ℕ),
      (Trial.length w m : ℝ) ≤ (3 + 4*a) * H a L J (m/4) →
      (Trial.length w m : ℝ) * tol a J (m/4) ≤ L.w (m/4) := by
  filter_upwards [eventually_ge_atTop 1, Scale.eventually_pow_eps 2 ((3 + 4*a)*2)
    zero_lt_one] with J hJ h w m hn
  exact (edge_cost ha hL hg hJ m hn).trans
    (mul_le_of_le_one_left (L.positive _).le h)

theorem eventually_tol_weight (ha : 1 < a) (hL : L.Square a) (hg : 1 < a * L.d) :
    ∀ᶠ J : ℕ in atTop, ∀ g : ℕ, tol a J g ≤ L.w g := by
  filter_upwards [eventually_ge_atTop 1, Scale.eventually_pow_eps 2 2 zero_lt_one]
    with J hJ h g
  have hp := (Scale.tol_pos (zero_lt_one.trans ha) J g).le
  apply (le_mul_of_one_le_left hp (Scale.H_one_le ha hL hg hJ g)).trans
  exact (Scale.H_tol_weight ha hL hg hJ g).trans
    (mul_le_of_le_one_left (L.positive _).le h)

end Kirchhoff.Gevrey.Drift
