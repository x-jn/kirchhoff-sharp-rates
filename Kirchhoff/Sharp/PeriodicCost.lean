module

public import Kirchhoff.Sharp.FarRecurrent

@[expose] public section

/-!
# Corresponding halves with different actual counts

The deep-return comparison is used only when both inputs pass the depth
cutoff. Each half has at most D remaining inputs, even when a shortened
half has fewer than D returns. Their total contribution is bounded before
dividing by the actual count.
-/

noncomputable section
namespace Kirchhoff.Gevrey.FarBlock

open Finset

variable {n m D l : ℕ} {L : Shift} {a C V M P : ℝ} {out : Bool}
  {r s f g : ℕ → ℝ}

def shallow (out : Bool) (D n i : ℕ) : ℝ :=
  if (if out then n-i else i) < D then 1 else 0

theorem shallow_nonneg (out : Bool) (D n i : ℕ) : 0 ≤ shallow out D n i := by
  unfold shallow
  split_ifs <;> norm_num

theorem shallow_sum (out : Bool) (D n : ℕ) :
    (∑ i ∈ range n, shallow out D n i) ≤ D := by
  let S := (range n).filter (fun i => (if out then n-i else i) < D)
  have h : S ⊆ Ico (if out then n-D else 0) (if out then n else D) := by
    intro i hi
    simp only [S, mem_filter, mem_range] at hi
    simp only [mem_Ico]
    cases out <;> simp at hi ⊢ <;> omega
  have hcard := card_le_card h
  rw [Nat.card_Ico] at hcard
  have hs : S.card ≤ D := by
    cases out <;> simp at hcard <;> omega
  unfold shallow
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact Nat.cast_le.mpr hs

def meanFactor (M C P V : ℝ) (D : ℕ) : ℝ :=
  (2*M+C*(1+P)) * (2*(V+D)+1)

theorem meanFactor_nonneg (hM : 0 ≤ M) (hC : 0 ≤ C) (hP : 0 ≤ P) (hV : 0 ≤ V)
    (D : ℕ) : 0 ≤ meanFactor M C P V D := by
  unfold meanFactor
  positivity

/-- Averaging over all cross-pairs removes any requirement that the two
lists have the same length. Only the absolute size of the exceptions is
used outside the region of the perturbation estimate. -/
theorem mean_difference (hg : 1 < a * L.d)
    (hn : (a * L.d)^l ≤ (n : ℝ)) (hm : (a * L.d)^l ≤ (m : ℝ))
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hP : 0 ≤ P) (hV : 0 ≤ V)
    (hr : (∑ i ∈ range n, r i) ≤ V) (hs : (∑ j ∈ range m, s j) ≤ V)
    (hr₀ : ∀ i, 0 ≤ r i) (hs₀ : ∀ j, 0 ≤ s j)
    (hf : ∀ i < n, |f i| ≤ M) (hg' : ∀ j < m, |g j| ≤ M)
    (h : ∀ i < n, ∀ j < m, D ≤ (if out then n-i else i) →
      D ≤ (if out then m-j else j) →
      |f i - g j| ≤ C * (r i + s j + P * L.w l)) :
    |average n f - average m g| ≤ meanFactor M C P V D * amplitude a L l := by
  unfold meanFactor
  apply average_sub_le_amplitude (r := fun i => r i + shallow out D n i)
    (s := fun j => s j + shallow out D m j) hg hn hm (by positivity) (by positivity)
  · rw [sum_add_distrib]
    exact add_le_add hr (shallow_sum out D n)
  · rw [sum_add_distrib]
    exact add_le_add hs (shallow_sum out D m)
  intro i hi j hj
  have hr' := hr₀ i
  have hs' := hs₀ j
  have hw := (L.positive l).le
  have hx := shallow_nonneg out D n i
  have hy := shallow_nonneg out D m j
  have hbad (hij : 1 ≤ shallow out D n i + shallow out D m j) :
      |f i - g j| ≤ (2*M+C*(1+P)) *
        (r i + shallow out D n i + (s j + shallow out D m j) + L.w l) := by
    apply (abs_sub _ _).trans
    apply (add_le_add (hf i hi) (hg' j hj)).trans
    rw [← two_mul]
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ C*(1+P))).trans
      (le_mul_of_one_le_right (by positivity) (by linarith only [hr',hs',hw,hij]))
  by_cases hi' : (if out then n-i else i) < D
  · exact hbad (by rw [shallow, ite_eq_left hi']; exact le_add_of_nonneg_right hy)
  by_cases hj' : (if out then m-j else j) < D
  · exact hbad (by unfold shallow; rw [ite_eq_left hj']; exact le_add_of_nonneg_left hx)
  apply (h i hi j hj (le_of_not_gt hi') (le_of_not_gt hj')).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (by positivity : 0 ≤ 2*M)) (by positivity))
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  linarith only [hw,hx,hy,mul_nonneg hP hr',mul_nonneg hP hs',mul_nonneg hP hx,mul_nonneg hP hy]

#print axioms shallow_sum
#print axioms mean_difference

end Kirchhoff.Gevrey.FarBlock
