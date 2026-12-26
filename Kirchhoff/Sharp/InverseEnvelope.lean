module

public import Kirchhoff.Sharp.Window
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A monotone minorant for every admissible spectral weight

The infimum over future frequencies has the same two-sided window
bounds. This step requires no measurability or monotonicity of the
original weight. The compensating monotonicity is provided by the
unrounded waiting times on the geometric grid.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Filter Real Set Gevrey

/-- The values on nonpositive frequencies play no role. -/
def lowerWeight (φ : ℝ → ℝ) (x : ℝ) := sInf (φ '' Ici x)

variable {a x V : ℝ} {L : Shift} {φ : ℝ → ℝ}

private theorem wait_increases (ha : 1 < a) (hg : 1 ≤ a*L.d) :
    Monotone (fun j : ℕ => a^j * L.w j) := by
  have ha' := one_pos.trans ha
  apply monotone_nat_of_le_succ
  intro j
  calc
    _ ≤ a^j * L.w j * (a*L.d) :=
      le_mul_of_one_le_right (mul_pos (pow_pos ha' _) (L.positive _)).le hg
    _ = a^(j+1) * (L.w j * L.d) := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (L.step j) (pow_pos ha' _).le

theorem Window.lower_tail (hW : Window a L φ) (ha : 1 < a) (hg : 1 ≤ a*L.d) (hV : 0 < V) :
    ∃ m > 0, ∀ (j : ℕ) (y : ℝ), V*a^j ≤ y → m * (a^j * L.w j) ≤ φ y := by
  have ha' := one_pos.trans ha
  obtain ⟨m,hm,_,_,he⟩ := hW V hV (V*a) (mul_pos hV ha')
  refine ⟨m,hm,fun j y hy => ?_⟩
  have h₀ := mul_pos hV (pow_pos ha' j)
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near ((one_le_div h₀).mpr hy) ha
  have h₁ : V*a^(j+k) ≤ y := by
    rw [pow_add, ← mul_assoc]
    exact (le_div_iff₀' h₀).mp hk
  have h₂ : y ≤ V*a*a^(j+k) := by
    apply ((div_lt_iff₀ h₀).mp hk').le.trans_eq
    rw [pow_add, pow_succ]
    ring
  exact (mul_le_mul_of_nonneg_left (wait_increases ha hg (Nat.le_add_right j k))
    hm.le).trans (he _ _ h₁ h₂).1

theorem Window.lowerWeight_pos (hW : Window a L φ) (ha : 1 < a) (hg : 1 ≤ a*L.d)
    (hx : 0 < x) : 0 < lowerWeight φ x := by
  obtain ⟨m,hm,he⟩ := hW.lower_tail ha hg hx
  apply hm.trans_le
  refine le_csInf (show (φ '' Ici x).Nonempty from ⟨φ x,x,le_rfl,rfl⟩) ?_
  rintro _ ⟨y,hy,rfl⟩
  simpa only [pow_zero,L.initial,one_mul,mul_one] using he 0 y (by simpa using hy)

theorem Window.lowerWeight_le (hW : Window a L φ) (ha : 1 < a) (hg : 1 ≤ a*L.d)
    (hx : 0 < x) : lowerWeight φ x ≤ φ x := by
  obtain ⟨m,hm,he⟩ := hW.lower_tail ha hg hx
  refine csInf_le ?_ (show φ x ∈ φ '' Ici x from ⟨x,le_rfl,rfl⟩)
  refine ⟨m, ?_⟩
  rintro _ ⟨y,hy,rfl⟩
  simpa only [pow_zero,L.initial,one_mul,mul_one] using he 0 y (by simpa using hy)

theorem Window.lowerWeight_mono (hW : Window a L φ) (ha : 1 < a) (hg : 1 ≤ a*L.d) :
    MonotoneOn (lowerWeight φ) (Ioi 0) := by
  intro x hx y hy hxy
  obtain ⟨m,hm,he⟩ := hW.lower_tail ha hg (show 0 < x from hx)
  refine le_csInf (show (φ '' Ici y).Nonempty from ⟨φ y,y,le_rfl,rfl⟩) ?_
  rintro _ ⟨z,hz,rfl⟩
  refine csInf_le ?_ (show φ z ∈ φ '' Ici x from ⟨z,hxy.trans hz,rfl⟩)
  refine ⟨m, ?_⟩
  rintro _ ⟨w,hw,rfl⟩
  simpa only [pow_zero,L.initial,one_mul,mul_one] using he 0 w (by simpa using hw)

theorem Window.minorant (hW : Window a L φ) (ha : 1 < a) (hg : 1 ≤ a*L.d) :
    Window a L (lowerWeight φ) := by
  have ha' := one_pos.trans ha
  intro V hV U hU
  obtain ⟨m,hm,he⟩ := hW.lower_tail ha hg hV
  obtain ⟨_,_,M,hM,hu⟩ := hW V hV U hU
  refine ⟨m,hm,M,hM,fun j x hx hx' => ⟨?_, ?_⟩⟩
  · refine le_csInf (show (φ '' Ici x).Nonempty from ⟨φ x,x,le_rfl,rfl⟩) ?_
    rintro _ ⟨y,hy,rfl⟩
    exact he j y (hx.trans hy)
  · exact (hW.lowerWeight_le ha hg ((mul_pos hV (pow_pos ha' j)).trans_le hx)).trans
      (hu j x hx hx').2

theorem Window.lowerWeight_compare (hW : Window a L φ) (ha : 1 < a) (hg : 1 ≤ a*L.d) :
    ∃ C > 0, ∀ x ≥ 1, 0 < lowerWeight φ x ∧
      lowerWeight φ x ≤ φ x ∧ φ x ≤ C * lowerWeight φ x := by
  have ha' := one_pos.trans ha
  obtain ⟨m,hm,_,_,hl⟩ := hW.minorant ha hg 1 one_pos a ha'
  obtain ⟨_,_,M,hM,hu⟩ := hW 1 one_pos a ha'
  refine ⟨M/m, by positivity, fun x hx => ?_⟩
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near hx ha
  have hx' := one_pos.trans_le hx
  have hl' : 1*a^j ≤ x := by simpa using hj
  have hu' : x ≤ a*a^j := by simpa only [pow_succ'] using hj'.le
  refine ⟨hW.lowerWeight_pos ha hg hx', hW.lowerWeight_le ha hg hx', ?_⟩
  apply (hu j x hl' hu').2.trans
  rw [div_mul_eq_mul_div, le_div_iff₀ hm, mul_assoc, mul_comm _ m]
  exact mul_le_mul_of_nonneg_left (hl j x hl' hu').1 hM.le

theorem Admissible.minorant (h : Admissible φ) : Admissible (lowerWeight φ) := by
  intro a ha
  obtain ⟨L,hg,hW⟩ := h a ha
  exact ⟨L,hg,hW.minorant ha hg.growth.le⟩

#print axioms Admissible.minorant
#print axioms Window.minorant
#print axioms Window.lowerWeight_compare

end Kirchhoff.Sharp
