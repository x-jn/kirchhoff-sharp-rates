module

public import Kirchhoff.Sharp.PeriodicNaturalGrid
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

/-!
# The tail comparison implies summability

A block from n times b^l to n times b^(l+1) has mass at most half
the mass at its indexing generation l. The estimate can be absorbed
on each finite partial sum, without assuming any convergence beforehand.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Finset Real

private theorem sum_by_blocks {u : ℕ → ℝ} {n b : ℕ}
    (hu : ∀ j, 0 ≤ u j) (hn : 0 < n) (hb : 1 < b)
    (h : ∀ l j : ℕ, n * b^l ≤ j → (j : ℝ) * u j ≤ u l / (2*b)) :
    Summable u := by
  let N := fun l : ℕ => n * b^l
  let S := fun m : ℕ => ∑ j ∈ range m, u j
  have hb₀ := Nat.zero_lt_of_lt hb
  have hp (l : ℕ) : 0 < N l := Nat.mul_pos hn (pow_pos hb₀ l)
  have he (l : ℕ) : N (l+1) = N l * b := by unfold N; rw [pow_succ, mul_assoc]
  have hmono : StrictMono N := by
    apply strictMono_nat_of_lt_succ
    intro l
    rw [he]
    exact lt_mul_of_one_lt_right (hp l) hb
  have hsum (l : ℕ) : S (N (l+1)) - S (N l) ≤ (1/2 : ℝ) * u l := by
    have hn₀ : 0 < (N l : ℝ) := by exact_mod_cast hp l
    have hu₀ := hu l
    unfold S
    rw [← sum_Ico_eq_sub _ (hmono (Nat.lt_succ_self l)).le]
    calc
      _ ≤ ∑ _j ∈ Ico (N l) (N (l+1)), (u l / (2*b) / N l) := by
        refine sum_le_sum fun j hj => ?_
        have hj' := (mem_Ico.mp hj).1
        rw [le_div_iff₀ hn₀, mul_comm]
        exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj') (hu j)).trans (h l j hj')
      _ ≤ (N (l+1) : ℝ) * (u l / (2*b) / N l) := by
        rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le ..)) (by positivity)
      _ = _ := by rw [he, Nat.cast_mul]; field_simp
  have hbound (m : ℕ) : S m ≤ 2 * S (N 0) := by
    have h₁ : S (N m) - S (N 0) ≤ (1/2 : ℝ) * S m := by
      have hs := sum_le_sum (s := range m) fun l _ => hsum l
      rw [← Finset.mul_sum] at hs
      exact (sum_range_sub (fun l => S (N l)) m).symm.le.trans hs
    have h₂ : S m ≤ S (N m) := sum_le_sum_of_subset_of_nonneg
      (range_mono (hmono.id_le m)) (fun j _ _ => hu j)
    linarith only [h₁,h₂]
  refine summable_of_sum_le (c := 2 * S (N 0)) hu (fun s => ?_)
  apply le_trans _ (hbound (s.sup id + 1))
  apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => hu j)
  intro j hj
  exact mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))

/-- The physical tail condition itself implies nonquasianalytic summability
when the weight is positive and of at most linear growth on the tail. -/
theorem LogTail.summable {φ : ℝ → ℝ} {a A : ℝ} (ht : LogTail φ) (ha : 1 < a)
    (hp : ∀ x ≥ (1 : ℝ), 0 < φ x) (hA : 0 < A) (hu : ∀ x ≥ (1 : ℝ), φ x ≤ A * x) :
    Summable (fun j : ℕ => φ (a^j) / a^j) := by
  have ha₀ := zero_lt_one.trans ha
  have hlog := Real.log_pos ha
  obtain ⟨b,hb'⟩ := exists_nat_gt a
  have hb : 1 < b := by exact_mod_cast ha.trans hb'
  have hb₀ := Nat.zero_lt_of_lt hb
  obtain ⟨B,hB,hcut⟩ := ht (log a / (2*b)) (by positivity)
  obtain ⟨n,hn'⟩ := exists_nat_gt (B*A / log a)
  have hn : 0 < n := by exact_mod_cast (show 0 < (n : ℝ) by exact lt_trans (by positivity) hn')
  apply sum_by_blocks _ hn hb
  · intro l j hj
    have hxy : B * φ (a^l) ≤ log (a^j) := by
      rw [Real.log_pow]
      apply (mul_le_mul_of_nonneg_left (hu _ (one_le_pow₀ ha.le)) hB.le).trans
      rw [← mul_assoc]
      have hj' : (n : ℝ) * (b : ℝ)^l ≤ j := by exact_mod_cast hj
      apply le_trans _ (mul_le_mul_of_nonneg_right hj' hlog.le)
      rw [mul_right_comm (n : ℝ)]
      exact mul_le_mul ((div_le_iff₀ hlog).mp hn'.le) (pow_le_pow_left₀ ha₀.le hb'.le _)
        (by positivity) (by positivity)
    have h := hcut _ (one_le_pow₀ ha.le) _ (one_le_pow₀ ha.le) hxy
    rw [Real.log_pow] at h
    apply le_of_mul_le_mul_left _ hlog
    rw [← mul_assoc, mul_comm (log a) (j : ℝ)]
    exact h.trans_eq (by ring)
  · intro j
    exact div_nonneg (hp _ (one_le_pow₀ ha.le)).le (pow_nonneg ha₀.le _)

#print axioms LogTail.summable

end Kirchhoff.Sharp
