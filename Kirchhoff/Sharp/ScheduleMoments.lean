module

public import Kirchhoff.Sharp.ScheduleMomentBlock
public import Kirchhoff.Sharp.Window
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

/-!
# Every finite iterated logarithmic moment for the linear test

The n-th multiplier is the product of the first n iterated logarithms
of the generation index, with the fixed positive floor at small indices.
This is a necessary property of the linear relative-tail test alone.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Gevrey Filter Finset

namespace Schedule.Moments

variable {a K C : ℝ} {S : Shift}

private theorem transpose (s : Finset ℕ) (K : ℝ) (f g : ℕ → ℝ) :
    (∑ j ∈ s, (∑ l ∈ block K j, f l) * g j) =
      ∑ l ∈ s.biUnion (block K), f l *
        (∑ j ∈ s.filter (fun j => l ∈ block K j), g j) := by
  let U := s.biUnion (block K)
  calc
    _ = ∑ j ∈ s, ∑ l ∈ U, if l ∈ block K j then f l * g j else 0 := by
      refine sum_congr rfl fun j hj => ?_
      have he : U.filter (fun l => l ∈ block K j) = block K j := by
        ext l
        rw [mem_filter]
        exact ⟨And.right, fun hl => ⟨mem_biUnion.mpr ⟨j,hj,hl⟩,hl⟩⟩
      rw [← sum_filter, he, sum_mul]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun l _ => ?_
      rw [← sum_filter, mul_sum]

private theorem sum_step (ha : 1 < a) (hK : 1 ≤ K) (hs : 4 * log a ≤ K)
    (hC : 1 ≤ C) (hT : ∀ l : ℕ, ∀ s : Finset ℕ,
      (∀ j ∈ s, a^l ≤ max (exp K) (j:ℝ)) → (∑ j ∈ s, S.w j) ≤ C * S.w l)
    (n : ℕ) (hn : Summable (fun j : ℕ => iterFactor 1 n j * S.w j)) (s : Finset ℕ) :
    (∑ j ∈ s, iterFactor 1 (n+1) j * S.w j) ≤
      K ^ (1+(n:ℝ)) * (C * (∑' l : ℕ, iterFactor 1 n l * S.w l)) := by
  have hK₀ := zero_lt_one.trans_le hK
  have hC₀ := zero_lt_one.trans_le hC
  let U := s.biUnion (block K)
  calc
    _ ≤ K ^ (1+(n:ℝ)) *
        ∑ j ∈ s, (∑ l ∈ block K j, iterFactor 1 n l) * S.w j := by
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (block_cost hK n j) (S.positive _).le
    _ ≤ _ := by
      rw [transpose s K (fun l : ℕ => iterFactor 1 n l) S.w]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply le_trans _ (mul_le_mul_of_nonneg_left (hn.sum_le_tsum U
        (fun l _ => mul_nonneg (product_pos n l).le (S.positive l).le)) hC₀.le)
      rw [mul_sum]
      refine sum_le_sum fun l _ => ?_
      rw [mul_left_comm C]
      apply mul_le_mul_of_nonneg_left _ (product_pos _ _).le
      exact hT l _ (fun j hj => block_allowed ha hK hs (mem_filter.mp hj).2)

/-- A necessary condition on durations, at any fixed frequency ratio. -/
theorem summable (ha : 1 < a) (h : S.Good a) (n : ℕ) :
    Summable (fun j : ℕ => iterFactor 1 n j * S.w j) := by
  let K := max 1 (4 * log a)
  have hK : 1 ≤ K := le_max_left _ _
  have hs : 4 * log a ≤ K := le_max_right _ _
  obtain ⟨C, hC, hT⟩ := tail_uniform ha h (exp K)
  induction n with
  | zero => simpa only [iterFactor, sub_self, Real.rpow_zero, one_mul] using S.sums
  | succ n ih =>
    exact summable_of_sum_le
      (fun j => mul_nonneg (product_pos _ _).le (S.positive j).le) (sum_step ha hK hs hC hT n ih)

end Schedule.Moments

/-- A formulation on the spectral weight, free of the normalized profile. -/
theorem Admissible.log_moments {φ : ℝ → ℝ} (h : Admissible φ) {a : ℝ}
    (ha : 1 < a) (n : ℕ) :
    Summable (fun j : ℕ => iterFactor 1 n j * (φ (a^j) / a^j)) := by
  obtain ⟨S,hS,hw⟩ := h a ha
  obtain ⟨c,hc,C,_,hC⟩ := hw 1 zero_lt_one 1 zero_lt_one
  have ha₀ := zero_lt_one.trans ha
  have h₀ (j : ℕ) := hC j (a^j) (one_mul _).le (one_mul _).ge
  apply Summable.of_nonneg_of_le _ _ ((Schedule.Moments.summable ha hS n).mul_left C)
  · intro j
    have hw' := S.positive j
    exact mul_nonneg (Schedule.Moments.product_pos _ _).le
      (div_nonneg ((show 0 ≤ c*(a^j * S.w j) by positivity).trans (h₀ j).1) (by positivity))
  · intro j
    rw [mul_left_comm C]
    apply mul_le_mul_of_nonneg_left _ (Schedule.Moments.product_pos _ _).le
    rw [div_le_iff₀ (by positivity : 0 < a^j), mul_assoc, mul_comm (S.w j)]
    exact (h₀ j).2

end Kirchhoff.Sharp

