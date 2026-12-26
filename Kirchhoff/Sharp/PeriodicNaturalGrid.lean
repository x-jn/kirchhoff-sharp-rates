module

public import Kirchhoff.Sharp.PeriodicCap
public import Kirchhoff.Sharp.Window
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# Passing between samples and a condition on physical frequencies

The quadratic transport condition compares a large frequency y with a
lower frequency x when log y is large compared with the weight at x.
The comparison is uniform in both frequencies, independently of the
geometric grid used to test the condition.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Gevrey

/-- A tail condition expressed entirely in the physical weight. -/
def LogTail (φ : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 < B ∧
    ∀ x ≥ (1 : ℝ), ∀ y ≥ (1 : ℝ), B * φ x ≤ log y →
      log y * (φ y / y) ≤ ε * (φ x / x)

namespace Grid

variable {a c C : ℝ} {L : Shift} {φ : ℝ → ℝ}

/-- One pair of constants for both the count and the duration. -/
structure Bounds (a : ℝ) (L : Shift) (φ : ℝ → ℝ) (c C : ℝ) : Prop where
  small : 0 < c
  large : 0 < C
  count : ∀ (j : ℕ) (x : ℝ), a^j ≤ x → x ≤ a^(j+1) →
    c * (a^j * L.w j) ≤ φ x ∧ φ x ≤ C * (a^j * L.w j)
  duration : ∀ (j : ℕ) (x : ℝ), a^j ≤ x → x ≤ a^(j+1) →
    c * L.w j ≤ φ x / x ∧ φ x / x ≤ C * L.w j

theorem bounds (ha : 1 < a) (h : Window a L φ) : ∃ c C, Bounds a L φ c C := by
  have ha₀ := zero_lt_one.trans ha
  obtain ⟨c,hc,C,hC,hb⟩ := h 1 one_pos a ha₀
  have hv (j : ℕ) (x : ℝ) (hx : a^j ≤ x) (hu : x ≤ a^(j+1)) :=
    hb j x (by simpa) (by rwa [← pow_succ'])
  refine ⟨c/a,C,div_pos hc ha₀,hC,?_,?_⟩
  · intro j x hx hu
    have hw := L.positive j
    exact ⟨(mul_le_mul_of_nonneg_right (div_le_self hc.le ha.le)
      (by positivity)).trans (hv j x hx hu).1, (hv j x hx hu).2⟩
  · intro j x hx hu
    have hx₀ := (pow_pos ha₀ j).trans_le hx
    have hw := L.positive j
    constructor
    · rw [le_div_iff₀ hx₀]
      apply le_trans _ (hv j x hx hu).1
      apply (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ c/a*L.w j)).trans_eq
      rw [pow_succ]
      field_simp
    · rw [div_le_iff₀ hx₀]
      apply (hv j x hx hu).2.trans
      rw [mul_comm (a^j), ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hx (by positivity)

theorem Bounds.sample (h : Bounds a L φ c C) (ha : 1 < a) (j : ℕ) :
    c * L.w j ≤ φ (a^j) / a^j ∧ φ (a^j) / a^j ≤ C * L.w j :=
  h.duration j _ le_rfl (pow_le_pow_right₀ ha.le (Nat.le_succ _))

theorem Bounds.tail (h : Bounds a L φ c C) (ha : 1 < a) (hg : 1 < a * L.d)
    (ht : L.WeakTail a) : LogTail φ := by
  intro ε hε
  have hc := h.small
  have hC := h.large
  have hlog := Real.log_pos ha
  let η := ε*c / (log a*C)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨B,hB,hcut⟩ := ht η hη
  refine ⟨(B+1)*log a/c,by positivity,?_⟩
  intro x hx y hy hxy
  obtain ⟨l,hl,hu⟩ := exists_nat_pow_near hx ha
  obtain ⟨j,hj,hv⟩ := exists_nat_pow_near hy ha
  have hw := L.positive j
  have hhigh : log y ≤ ((j : ℝ)+1)*log a := by
    simpa only [Real.log_pow, Nat.cast_add, Nat.cast_one] using
      Real.log_le_log (zero_lt_one.trans_le hy) hv.le
  have hlow : B * (a^l * L.w l) ≤ (j : ℝ) := by
    have h₀ : 1 ≤ a^l * L.w l :=
      (one_le_pow₀ hg.le).trans (Shift.geometric_floor ha hg l)
    have h₁ : (B+1) * (a^l * L.w l) * log a ≤ ((j : ℝ)+1)*log a := by
      apply le_trans _ (hxy.trans hhigh)
      apply le_trans _ (mul_le_mul_of_nonneg_left (h.count l x hl hu.le).1
        (by positivity : 0 ≤ (B+1)*log a/c))
      exact le_of_eq (by field_simp)
    linarith only [le_of_mul_le_mul_right h₁ hlog,h₀]
  calc
    _ ≤ log y * (C * L.w j) :=
      mul_le_mul_of_nonneg_left (h.duration j y hj hv.le).2 (Real.log_nonneg hy)
    _ ≤ (((j : ℝ)+1)*log a) * (C * L.w j) := mul_le_mul_of_nonneg_right hhigh (by positivity)
    _ = log a*C * (((j : ℝ)+1) * L.w j) := by ring
    _ ≤ log a*C * (η * L.w l) := mul_le_mul_of_nonneg_left (hcut l j hlow) (by positivity)
    _ = ε * (c * L.w l) := by unfold η; field_simp
    _ ≤ ε * (φ x / x) := mul_le_mul_of_nonneg_left (h.duration l x hl hu.le).1 hε.le

theorem Bounds.weakTail (h : Bounds a L φ c C) (ha : 1 < a) (hg : 1 < a * L.d)
    (ht : LogTail φ) : L.WeakTail a := by
  intro ε hε
  have hc := h.small
  have hC := h.large
  have hlog := Real.log_pos ha
  let η := ε * (log a*c) / (2*C)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨B,hB,hcut⟩ := ht η hη
  refine ⟨B*C/log a+1,by positivity,?_⟩
  intro l j hj
  have h₀ : 1 ≤ a^l * L.w l :=
    (one_le_pow₀ hg.le).trans (Shift.geometric_floor ha hg l)
  have hj₁ : 1 ≤ (j : ℝ) := le_trans (one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_left (by positivity : 0 ≤ B*C/log a)) h₀) hj
  have hcut' : B * φ (a^l) ≤ log (a^j) := by
    rw [Real.log_pow]
    apply (mul_le_mul_of_nonneg_left (h.count l _ le_rfl
      (pow_le_pow_right₀ ha.le (Nat.le_succ _))).2 hB.le).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right hj hlog.le)
    calc
      _ = B*C/log a * (a^l * L.w l) * log a := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) (zero_le_one.trans h₀)) hlog.le
  have ht' := hcut _ (one_le_pow₀ ha.le) _ (one_le_pow₀ ha.le) hcut'
  have hw := L.positive j
  apply le_of_mul_le_mul_left _ (mul_pos hlog hc)
  calc
    _ ≤ log a*c * (2*(j : ℝ) * L.w j) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by linarith only [hj₁]) hw.le) (by positivity)
    _ = 2 * (log (a^j) * (c * L.w j)) := by rw [Real.log_pow]; ring
    _ ≤ 2 * (log (a^j) * (φ (a^j) / a^j)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.sample ha j).1
        (Real.log_nonneg (one_le_pow₀ ha.le))) zero_le_two
    _ ≤ 2 * (η * (C * L.w l)) := mul_le_mul_of_nonneg_left
      (ht'.trans (mul_le_mul_of_nonneg_left (h.sample ha l).2 hη.le)) zero_le_two
    _ = _ := by unfold η; field_simp

end Grid

theorem Window.square_iff_logTail {φ : ℝ → ℝ} {a : ℝ} {L : Shift}
    (h : Window a L φ) (ha : 1 < a) (hg : 1 < a * L.d) :
    L.Square a ↔ LogTail φ := by
  obtain ⟨c,C,hb⟩ := Grid.bounds ha h
  exact ⟨fun hs => hb.tail ha hg (hs.weakTail ha),
    fun ht => (hb.weakTail ha hg ht).square ha hg⟩

#print axioms Window.square_iff_logTail

end Kirchhoff.Sharp
