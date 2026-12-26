module

public import Kirchhoff.Sharp.InverseDoubleTail
public import Kirchhoff.Sharp.Window

@[expose] public section

/-!
# A normalized clock at the first iterated logarithm

The clock uses one shift chosen from a tail of the real half-line.
This absorbs the variation of both factors in consecutive ratios.
-/

noncomputable section
namespace Kirchhoff.Sharp.Schedule

open Real Filter Gevrey
open scoped Topology

variable {a L q y R : ℝ}

private theorem doubleWait_antitone (hL : 1 < L) (hq : 0 ≤ q) :
    Antitone (doubleWait L q) := by
  intro i j hij
  have hi := hL.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) i))
  have hx := zero_lt_one.trans hi
  have hxy : L+i ≤ L+j := add_le_add le_rfl (Nat.cast_le.mpr hij)
  have h₁ := Real.log_pos hi
  exact one_div_le_one_div_of_le (by positivity : 0 < (L+i)*log (L+i)^q)
    (mul_le_mul hxy (Real.rpow_le_rpow h₁.le (Real.log_le_log hx hxy) hq)
      (by positivity) (hx.le.trans hxy))

private theorem denominator_step (hy : exp 1 ≤ y) (hq : 0 ≤ q)
    (hr : (1 + y⁻¹) * (1 + y⁻¹) ^ q ≤ R) :
    (y+1) * log (y+1) ^ q ≤ y * log y ^ q * R := by
  have hy₀ := (exp_pos _).trans_le hy
  have hy' : 1 ≤ log y := by simpa only [Real.log_exp] using Real.log_le_log (exp_pos _) hy
  have hlog := zero_lt_one.trans_le hy'
  have he : y + 1 = y * (1+y⁻¹) := by rw [mul_add, mul_one, mul_inv_cancel₀ hy₀.ne']
  have hl : log (y+1) ≤ log y * (1+y⁻¹) := by
    rw [he, Real.log_mul hy₀.ne' (by positivity), mul_add, mul_one]
    apply add_le_add le_rfl
    apply (Real.log_le_sub_one_of_pos (by positivity : 0 < 1+y⁻¹)).trans
    rw [add_sub_cancel_left]
    exact le_mul_of_one_le_left (by positivity) hy'
  have hp : 0 < log (y+1) := Real.log_pos (lt_add_of_pos_left _ hy₀)
  calc
    _ ≤ (y+1) * (log y * (1+y⁻¹)) ^ q :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp.le hl hq) (by positivity)
    _ = y * log y ^ q * ((1+y⁻¹) * (1+y⁻¹) ^ q) := by
      rw [he, Real.mul_rpow hlog.le (by positivity)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hr (by positivity)

/-- The clock and the constants are independent of the eventual integer
frequency dilation, the waiting scale and all finite truncations. -/
theorem normalize_double (ha : 1 < a) (hq : 1 < q) :
    ∃ L : ℝ, exp 1 ≤ L ∧ ∃ D > 0, ∃ S : Shift, 1 < a * S.d ∧
      ∀ j, S.w j = D * doubleWait L q j := by
  obtain ⟨R, hR, hR'⟩ := exists_between ha
  have hR₀ := zero_lt_one.trans hR
  have ht : Tendsto (fun x : ℝ => 1 + x⁻¹) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_add 1
  have hlim := ht.mul (ht.rpow_const (p := q) (Or.inl one_ne_zero))
  rw [Real.one_rpow, mul_one] at hlim
  obtain ⟨L, h⟩ := eventually_atTop.mp ((eventually_ge_atTop (exp 1)).and
    (hlim.eventually_le_const hR))
  have hL := (h L le_rfl).1
  have hL' := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hL
  let D := (doubleWait L q 0)⁻¹
  have hD : 0 < D := inv_pos.mpr (doubleWait_pos hL' q 0)
  have hq₀ := (zero_lt_one.trans hq).le
  have step (j : ℕ) : doubleWait L q j * R⁻¹ ≤ doubleWait L q (j+1) := by
    have hj := h (L+j) (le_add_of_nonneg_right (Nat.cast_nonneg _))
    have hy := (exp_pos _).trans_le hj.1
    have hy' : 0 < log (L+j+1) := Real.log_pos (lt_add_of_pos_left _ hy)
    rw [doubleWait, doubleWait, Nat.cast_add, Nat.cast_one, ← add_assoc,
      ← div_eq_mul_inv, div_div]
    exact one_div_le_one_div_of_le (by positivity) (denominator_step hj.1 hq₀ hj.2)
  refine ⟨L, hL, D, hD, {
    w := fun j => D * doubleWait L q j
    d := R⁻¹
    initial := inv_mul_cancel₀ (doubleWait_pos hL' q 0).ne'
    positive := fun j => mul_pos hD (doubleWait_pos hL' q j)
    decreasing := fun _ _ hij => mul_le_mul_of_nonneg_left (doubleWait_antitone hL' hq₀ hij) hD.le
    step := fun j => (mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left (step j) hD.le)
    sums := (doubleWait_tail hL' hq).1.mul_left D
  }, ?_, fun _ => rfl⟩
  change 1 < a * R⁻¹
  rw [← div_eq_mul_inv, one_lt_div hR₀]
  exact hR'

end Kirchhoff.Sharp.Schedule

