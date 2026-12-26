module

public import Kirchhoff.Sharp.FarGeometric
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section

/-!
# Geometric smoothing of samples

A uniform two-sided ratio bound over a fixed number of steps suffices for
a duration profile. Averaging consecutive samples geometrically makes
the adjacent ratio the corresponding root of the long ratio.
-/

noncomputable section
namespace Kirchhoff.Sharp.Dilation

open Gevrey Real Finset

variable {S : ℕ → ℝ} {a p q : ℝ} {k : ℕ}

private def blockProd (S : ℕ → ℝ) (k j : ℕ) : ℝ :=
  ∏ i ∈ range k, S (j+i)

private theorem cancel (S : ℕ → ℝ) (k j : ℕ) :
    blockProd S k (j+1) * S j = blockProd S k j * S (j+k) := by
  have he := (prod_range_succ' (fun i => S (j+i)) k).symm.trans
    (prod_range_succ (fun i => S (j+i)) k)
  simpa only [blockProd, Nat.add_zero, Nat.add_assoc, Nat.add_comm 1] using he

/-- Consecutive geometric means preserve comparability with the samples. -/
theorem smooth (hk : 0 < k) (hS : ∀ j, 0 < S j) (hm : Monotone S)
    (hp : 0 < p) (hq : 0 < q) (hr : ∀ j, p * S j ≤ S (j+k) ∧ S (j+k) ≤ q * S j) :
    ∃ B : ℕ → ℝ, (∀ j, S j ≤ B j ∧ B j ≤ q * S j) ∧
      ∀ j, B j * p ^ (k⁻¹ : ℝ) ≤ B (j+1) ∧ B (j+1) ≤ B j * q ^ (k⁻¹ : ℝ) := by
  have hP (j) : 0 < blockProd S k j := prod_pos fun _ _ => hS _
  have h₀ : 0 < (k⁻¹ : ℝ) := by positivity
  refine ⟨fun j => (blockProd S k j) ^ (k⁻¹ : ℝ), ?_, ?_⟩
  · intro j
    constructor
    · have h : S j ^ k ≤ blockProd S k j := by
        simpa only [blockProd, prod_const, card_range] using
          (prod_le_prod₀ (s := range k) (f := fun _ => S j) (g := fun i => S (j+i))
            (fun _ _ => (hS j).le) (fun _ _ => hm (Nat.le_add_right ..)))
      simpa only [pow_rpow_inv_natCast (hS j).le hk.ne'] using
        rpow_le_rpow (pow_nonneg (hS j).le _) h h₀.le
    · have h : blockProd S k j ≤ (q * S j) ^ k := by
        simpa only [blockProd, prod_const, card_range] using
          (prod_le_prod₀ (s := range k) (f := fun i => S (j+i)) (g := fun _ => q * S j)
            (fun _ _ => (hS _).le) fun _ hi =>
              (hm (Nat.add_le_add_left (mem_range.mp hi).le j)).trans (hr j).2)
      simpa only [pow_rpow_inv_natCast (mul_pos hq (hS j)).le hk.ne'] using
        rpow_le_rpow (hP j).le h h₀.le
  · intro j
    constructor
    · have h : blockProd S k j * p ≤ blockProd S k (j+1) := by
        apply le_of_mul_le_mul_right _ (hS j)
        rw [cancel, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hr j).1 (hP j).le
      simpa only [mul_rpow (hP j).le hp.le] using
        rpow_le_rpow (mul_pos (hP j) hp).le h h₀.le
    · have h : blockProd S k (j+1) ≤ blockProd S k j * q := by
        apply le_of_mul_le_mul_right _ (hS j)
        rw [cancel, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hr j).2 (hP j).le
      simpa only [mul_rpow (hP j).le hq.le] using
        rpow_le_rpow (hP (j+1)).le h h₀.le

private theorem normalize {B : ℕ → ℝ} {u v : ℝ} (ha : 1 < a)
    (hB : ∀ j, 0 < B j) (hu : 1 < u) (hv : 0 < v) (hv' : v < a)
    (hr : ∀ j, B j * u ≤ B (j+1) ∧ B (j+1) ≤ B j * v) :
    ∃ L : Shift, L.Good a ∧ (∀ j : ℕ, B j = B 0 * (a^j * L.w j)) ∧
      ∃ R < 1, ∀ j, L.w (j+1) ≤ L.w j * R := by
  have ha₀ := zero_lt_one.trans ha
  have hb := hB 0
  let w (j : ℕ) := B j / (B 0 * a^j)
  have hw0 : w 0 = 1 := by simp [w, hb.ne']
  have hw (j) : 0 < w j := div_pos (hB j) (by positivity)
  have hR : v / a < 1 := (div_lt_one ha₀).mpr hv'
  have hR₀ : 0 < v / a := by positivity
  have hupper (j) : w (j+1) ≤ w j * (v/a) := by
    unfold w
    rw [pow_succ]
    field_simp
    exact (hr j).2
  have hlower (j) : w j * (u/a) ≤ w (j+1) := by
    unfold w
    rw [pow_succ]
    field_simp
    exact (hr j).1
  have hm : Antitone w := antitone_nat_of_succ_le fun j =>
    (hupper j).trans (mul_le_of_le_one_right (hw j).le hR.le)
  have hs : Summable w := by
    refine Summable.of_nonneg_of_le (fun j => (hw j).le) ?_
      (summable_geometric_of_lt_one hR₀.le hR)
    intro j
    induction j with
    | zero => rw [hw0, pow_zero]
    | succ j ih =>
      rw [pow_succ]
      exact (hupper j).trans (mul_le_mul_of_nonneg_right ih hR₀.le)
  let L : Shift := ⟨w, u/a, hw0, hw, hm, hlower, hs⟩
  refine ⟨L, Shift.cap_of_geometric ha ?_ hR hupper, ?_, v/a, hR, hupper⟩
  · change 1 < a * (u / a)
    rwa [mul_div_cancel₀ _ ha₀.ne']
  · intro j
    change B j = B 0 * (a^j * (B j / (B 0 * a^j)))
    field_simp

/-- Growth over k steps strictly between 1 and the dilation a^k yields
a comparable sequence of waits with a uniform contraction of durations. -/
theorem shift_of_block (ha : 1 < a) (hk : 0 < k) (hS : ∀ j, 0 < S j)
    (hm : Monotone S) (hp : 1 < p) (hq : 0 < q) (hq' : q < a^k)
    (hr : ∀ j, p * S j ≤ S (j+k) ∧ S (j+k) ≤ q * S j) :
    ∃ L : Shift, L.Good a ∧
      (∃ A > 0, ∀ j : ℕ, S j ≤ A * (a^j * L.w j) ∧ A * (a^j * L.w j) ≤ q * S j) ∧
      ∃ R < 1, ∀ j, L.w (j+1) ≤ L.w j * R := by
  obtain ⟨B,hcmp,hratio⟩ := smooth hk hS hm (zero_lt_one.trans hp) hq hr
  have hB (j) := (hS j).trans_le (hcmp j).1
  have h₀ : 0 < (k⁻¹ : ℝ) := by positivity
  have hv : q ^ (k⁻¹ : ℝ) < a := by
    simpa only [pow_rpow_inv_natCast (zero_lt_one.trans ha).le hk.ne'] using
      rpow_lt_rpow hq.le hq' h₀
  obtain ⟨L,hL,he,hR⟩ := normalize ha hB (one_lt_rpow hp h₀) (rpow_pos_of_pos hq _) hv hratio
  exact ⟨L,hL,⟨B 0,hB 0,fun j => by rw [← he j]; exact hcmp j⟩,hR⟩

end Kirchhoff.Sharp.Dilation
