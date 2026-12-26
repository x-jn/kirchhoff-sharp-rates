module

public import Kirchhoff.Numerals
public import Kirchhoff.Sharp.PeriodicPhysical

@[expose] public section

/-!
# Scalar criteria tested only at the physical integers

The index n is the positive frequency itself. Its value at zero
is unconstrained. The ceiling extension agrees exactly at all physical
frequencies, so no change of radius is involved.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Gevrey

def integerExtension (v : ℕ → ℝ) (x : ℝ) := v ⌈x⌉₊

section
attribute [local instance] Kirchhoff.numeralTwo

structure IntegerWeight (v : ℕ → ℝ) : Prop where
  base : 0 < v 1
  growth : ∃ b : ℕ, 2 ≤ b ∧ ∀ n : ℕ, 1 ≤ n → 2 * v n ≤ v (b*n)
  durations : ∃ C > (0:ℝ), ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, n ≤ m → v m / m ≤ C * (v n / n)
  tail : ∀ ε > (0:ℝ), ∃ B > (0:ℝ), ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, 1 ≤ m →
    B * v n ≤ log m → log m * (v m / m) ≤ ε * (v n / n)

end

def IntegerWindow (a : ℝ) (L : Shift) (v : ℕ → ℝ) : Prop :=
  ∀ V > 0, ∀ U > 0, ∃ c > 0, ∃ C > 0, ∀ j n : ℕ, 1 ≤ n →
    V * a^j ≤ n → (n:ℝ) ≤ U * a^j →
    c * (a^j * L.w j) ≤ v n ∧ v n ≤ C * (a^j * L.w j)

variable {v : ℕ → ℝ} {a : ℝ} {L : Shift}

@[simp] theorem integerExtension_natCast (v : ℕ → ℝ) (n : ℕ) :
    integerExtension v n = v n := by simp [integerExtension]

@[simp] theorem integerExtension_freq (v : ℕ → ℝ) (n : ℕ) :
    integerExtension v (freq n) = v (n+1) := by
  rw [show freq n = ((n+1:ℕ):ℝ) by simp [freq],integerExtension_natCast]

private theorem ceil_pos {x : ℝ} (hx : 1 ≤ x) : 1 ≤ ⌈x⌉₊ := by
  exact_mod_cast hx.trans (Nat.le_ceil x)

private theorem ceil_bound {x : ℝ} (hx : 1 ≤ x) : (⌈x⌉₊:ℝ) ≤ 2*x :=
  (Nat.ceil_lt_add_one (zero_le_one.trans hx)).le.trans (by linarith only [hx])

private theorem integer_growth_iter {b : ℕ} (hb : 2 ≤ b)
    (hg : ∀ n : ℕ, 1 ≤ n → 2 * v n ≤ v (b*n)) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    2^k * v n ≤ v (b^k*n) := by
  have hb' : 0 < b := lt_of_lt_of_le (by decide) hb
  have hn' : 0 < n := hn
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',pow_succ',mul_assoc,mul_assoc b]
    exact (mul_le_mul_of_nonneg_left ih zero_le_two).trans
      (hg _ (show 0 < b^k*n from by positivity))

theorem IntegerWeight.positive (h : IntegerWeight v) (n : ℕ) (hn : 1 ≤ n) : 0 < v n := by
  obtain ⟨b,hb,hg⟩ := h.growth
  obtain ⟨C,hC,hd⟩ := h.durations
  have hb' : (1:ℝ) < b := by exact_mod_cast (show 1 < b from hb)
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (n:ℝ) hb'
  have hm : n ≤ b^k := by exact_mod_cast hk.le
  have hpos : 0 < v (b^k) := by
    simpa only [mul_one] using
      (mul_pos (pow_pos zero_lt_two k) h.base).trans_le (integer_growth_iter hb hg le_rfl k)
  have hm' : 0 < ((b^k:ℕ):ℝ) := hn'.trans_le (by exact_mod_cast hm)
  have hh := (div_pos hpos hm').trans_le (hd _ hn _ hm)
  exact pos_of_mul_pos_left (show 0 < v n * (n:ℝ)⁻¹ from
    pos_of_mul_pos_right hh hC.le) (inv_pos.mpr hn').le

/-- The integer dilation is iterated far enough to absorb both roundings. -/
private theorem ceiling_growth (h : IntegerWeight v) :
    ∃ A > (1:ℝ), ∀ x ≥ (1:ℝ), 2 * integerExtension v x ≤ integerExtension v (A*x) := by
  obtain ⟨b,hb,hg⟩ := h.growth
  have hb' : (1:ℝ) < b := by exact_mod_cast (show 1 < b from hb)
  obtain ⟨C,hC,hd⟩ := h.durations
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (4*C) one_lt_two
  have hk' : 4*C ≤ 2^(k+1) := by
    rw [pow_succ]
    exact hk.le.trans (le_mul_of_one_le_right (pow_pos zero_lt_two k).le one_le_two)
  let A := (b:ℝ)^(k+1)
  have hA : 1 < A := by
    unfold A
    rw [pow_succ']
    exact hb'.trans_le (le_mul_of_one_le_right (one_pos.trans hb').le (one_le_pow₀ hb'.le))
  have hA' := one_pos.trans hA
  refine ⟨A,hA,?_⟩
  intro x hx
  let n := ⌈x⌉₊
  let m := ⌈A*x⌉₊
  let p := b^(k+1)*n
  have hn : 1 ≤ n := ceil_pos hx
  have hm : 1 ≤ m := ceil_pos (one_le_mul_of_one_le_of_one_le hA.le hx)
  have hp : (p:ℝ) = A*n := by simp [p,A]
  have hmp : m ≤ p := by
    apply Nat.ceil_le.mpr
    rw [hp]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil x) hA'.le
  have hpm : (p:ℝ) ≤ 2*m := by
    rw [hp]
    apply le_trans (mul_le_mul_of_nonneg_left (ceil_bound hx) hA'.le)
    rw [mul_left_comm A 2]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil (A*x)) zero_le_two
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr (hm.trans hmp)
  have hv := h.positive m hm
  change 2*v n ≤ v m
  apply le_of_mul_le_mul_left _ (mul_pos zero_lt_two hC)
  calc
    _ = 4*C*v n := by ring
    _ ≤ 2^(k+1)*v n := mul_le_mul_of_nonneg_right hk' (h.positive n hn).le
    _ ≤ v p := integer_growth_iter hb hg hn (k+1)
    _ ≤ C * (v m / m) * p := (div_le_iff₀ hp').mp (hd _ hm _ hmp)
    _ ≤ C * (v m / m) * (2*m) := mul_le_mul_of_nonneg_left hpm (by positivity)
    _ = _ := by field_simp

private theorem duration_bounds (hv : IntegerWeight v) {x : ℝ} (hx : 1 ≤ x) :
    v ⌈x⌉₊ / ⌈x⌉₊ ≤ integerExtension v x / x ∧
      integerExtension v x / x ≤ 2 * (v ⌈x⌉₊ / ⌈x⌉₊) := by
  have hp := hv.positive _ (ceil_pos hx)
  have hx' := one_pos.trans_le hx
  have hn := hx'.trans_le (Nat.le_ceil x)
  unfold integerExtension
  constructor
  · exact div_le_div_of_nonneg_left hp.le hx' (Nat.le_ceil x)
  · rw [← mul_div_assoc,div_le_div_iff₀ hx' hn]
    exact (mul_le_mul_of_nonneg_left (ceil_bound hx) hp.le).trans_eq (by ring)

theorem IntegerWeight.natural (h : IntegerWeight v) :
    0 < integerExtension v 1 ∧ NaturalWeight (integerExtension v) := by
  refine ⟨by simpa [integerExtension] using h.base,ceiling_growth h,?_,?_⟩
  · obtain ⟨C,hC,hd⟩ := h.durations
    refine ⟨2*C,by positivity,?_⟩
    intro x hx y hy
    rw [mul_assoc]
    exact (duration_bounds h (hx.trans hy)).2.trans (mul_le_mul_of_nonneg_left
      ((hd _ (ceil_pos hx) _ (Nat.ceil_mono hy)).trans
        (mul_le_mul_of_nonneg_left (duration_bounds h hx).1 hC.le)) zero_le_two)
  · intro ε hε
    obtain ⟨B,hB,ht⟩ := h.tail (ε/2) (half_pos hε)
    refine ⟨B,hB,?_⟩
    intro x hx y hy hs
    have hlog := log_le_log (one_pos.trans_le hy) (Nat.le_ceil y)
    have htail := ht _ (ceil_pos hx) _ (ceil_pos hy) (hs.trans hlog)
    have hp := h.positive _ (ceil_pos hy)
    have h₀ : 0 ≤ v ⌈y⌉₊ / ⌈y⌉₊ := div_nonneg hp.le (Nat.cast_nonneg _)
    calc
      _ ≤ log y * (2 * (v ⌈y⌉₊ / ⌈y⌉₊)) :=
        mul_le_mul_of_nonneg_left (duration_bounds h hy).2 (log_nonneg hy)
      _ ≤ log ⌈y⌉₊ * (2 * (v ⌈y⌉₊ / ⌈y⌉₊)) :=
        mul_le_mul_of_nonneg_right hlog (mul_nonneg zero_le_two h₀)
      _ = 2 * (log ⌈y⌉₊ * (v ⌈y⌉₊ / ⌈y⌉₊)) := by ring
      _ ≤ 2 * (ε/2 * (v ⌈x⌉₊ / ⌈x⌉₊)) := mul_le_mul_of_nonneg_left htail zero_le_two
      _ = ε * (v ⌈x⌉₊ / ⌈x⌉₊) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (duration_bounds h hx).1 hε.le

theorem integerWindow_iff (ha : 1 < a) :
    IntegerWindow a L v ↔ Window a L (physicalWeight (integerExtension v)) := by
  constructor
  · intro h V hV U hU
    obtain ⟨c,hc,C,hC,hw⟩ := h V hV (U+2) (by positivity)
    refine ⟨c,hc,C,hC,?_⟩
    intro j x hx hx'
    have hp := (mul_pos hV (pow_pos (one_pos.trans ha) j)).trans_le hx
    have h₀ := (show (1:ℝ) ≤ max 1 x from le_max_left ..)
    have h₁ := (le_max_right 1 x).trans (Nat.le_ceil (max 1 x))
    apply hw j _ (ceil_pos h₀) (hx.trans h₁)
    have h₂ : max 1 x ≤ x+1 := max_le (by linarith only [hp]) (by linarith)
    have h₃ := Nat.ceil_lt_add_one (zero_le_one.trans h₀)
    have h₄ : (1:ℝ) ≤ a^j := one_le_pow₀ ha.le
    linarith only [h₂,h₃,h₄,hx']
  · intro h V hV U hU
    obtain ⟨c,hc,C,hC,hw⟩ := h V hV U hU
    refine ⟨c,hc,C,hC,?_⟩
    intro j n hn hx hy
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    simpa only [physicalWeight,max_eq_right hn',integerExtension_natCast] using hw j n hx hy

#print axioms integerExtension_freq
#print axioms IntegerWeight.positive
#print axioms IntegerWeight.natural
#print axioms integerWindow_iff

end Kirchhoff.Sharp
