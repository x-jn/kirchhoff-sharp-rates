module

public import Kirchhoff.Sharp.InverseInteger

@[expose] public section

/-!
# Equivalence between the integer criterion and the window test

The converse uses the lower growth at one factor and the bound by
later values. Thus it also gives growth for every sufficiently large
dilation, even when the samples oscillate.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Gevrey

variable {φ : ℝ → ℝ} {v : ℕ → ℝ}

theorem NaturalWeight.full_growth (h : NaturalWeight φ) (hp : 0 < φ 1) :
    ∃ A > (1:ℝ), ∀ x ≥ (1:ℝ), ∀ y ≥ A*x, 2 * φ x ≤ φ y := by
  obtain ⟨b,hb,hg⟩ := h.growth
  obtain ⟨D,hD,hd⟩ := h.bounded_by_later hp
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (2*D) one_lt_two
  have hb' := one_pos.trans hb
  refine ⟨b^k + 1,by linarith only [pow_pos hb' k],?_⟩
  intro x hx y hy
  have hx' := one_pos.trans_le hx
  have hy' : b^k*x ≤ y :=
    le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right one_pos.le) hx'.le) hy
  have hi (j : ℕ) : 2^j * φ x ≤ φ (b^j*x) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',pow_succ',mul_assoc,mul_assoc b]
      exact (mul_le_mul_of_nonneg_left ih zero_le_two).trans
        (hg _ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb.le) hx))
  apply le_of_mul_le_mul_left _ hD
  calc
    _ = 2 * D * φ x := by ring
    _ ≤ 2^k * φ x := mul_le_mul_of_nonneg_right hk.le (h.positive hp hx).le
    _ ≤ φ (b^k*x) := hi k
    _ ≤ _ := hd _ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb.le) hx) _ hy'

theorem NaturalWeight.on_integers (h : NaturalWeight φ) (hp : 0 < φ 1) :
    IntegerWeight (fun n => φ n) := by
  constructor
  · simpa only [Nat.cast_one] using hp
  · obtain ⟨b,hb,hg⟩ := h.full_growth hp
    have hc := hb.trans_le (Nat.le_ceil b)
    refine ⟨⌈b⌉₊,(by exact_mod_cast hc : 1 < ⌈b⌉₊),?_⟩
    intro n hn
    apply hg n (by exact_mod_cast hn)
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil b) (Nat.cast_nonneg n)
  · obtain ⟨C,hC,hd⟩ := h.durations
    exact ⟨C,hC,fun n hn m hm => hd n (by exact_mod_cast hn) m (by exact_mod_cast hm)⟩
  · intro ε hε
    obtain ⟨B,hB,ht⟩ := h.tail ε hε
    exact ⟨B,hB,fun n hn m hm => ht n (by exact_mod_cast hn) m (by exact_mod_cast hm)⟩

theorem integerWeight_iff :
    IntegerWeight v ↔ 0 < integerExtension v 1 ∧ NaturalWeight (integerExtension v) := by
  refine ⟨IntegerWeight.natural,?_⟩
  rintro ⟨hp,h⟩
  simpa only [integerExtension_natCast] using h.on_integers hp

theorem integerWeight_iff_window :
    IntegerWeight v ↔ ∃ a : ℝ, 1 < a ∧ ∃ L : Shift, L.Square a ∧ IntegerWindow a L v := by
  rw [integerWeight_iff,physicalWeight_iff]
  constructor
  · rintro ⟨a,ha,L,hs,hw⟩
    exact ⟨a,ha,L,hs,(integerWindow_iff ha).mpr hw⟩
  · rintro ⟨a,ha,L,hs,hw⟩
    exact ⟨a,ha,L,hs,(integerWindow_iff ha).mp hw⟩

theorem integerWeight_iff_every_window :
    IntegerWeight v ↔ ∀ a : ℝ, 1 < a → ∃ L : Shift, L.Square a ∧ IntegerWindow a L v := by
  rw [integerWeight_iff,physicalWeight_all_iff]
  constructor
  · intro h a ha
    obtain ⟨L,hs,hw⟩ := h a ha
    exact ⟨L,hs,(integerWindow_iff ha).mpr hw⟩
  · intro h a ha
    obtain ⟨L,hs,hw⟩ := h a ha
    exact ⟨L,hs,(integerWindow_iff ha).mp hw⟩

#print axioms NaturalWeight.full_growth
#print axioms NaturalWeight.on_integers
#print axioms integerWeight_iff
#print axioms integerWeight_iff_window
#print axioms integerWeight_iff_every_window

end Kirchhoff.Sharp
