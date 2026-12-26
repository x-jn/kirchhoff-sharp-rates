module

public import Kirchhoff.Sharp.ScheduleIterScale
public import Kirchhoff.Sharp.InverseIterTail
public import Kirchhoff.Sharp.Window

@[expose] public section

/-!
# Choosing a single clock shift for all generations

The normalized wait is decreasing, and its unscaled length grows by a
uniform factor strictly greater than one. The proof works for arbitrary
real q > 1 and every fixed finite depth.
-/

noncomputable section
namespace Kirchhoff.Sharp.Schedule

open Real Filter Gevrey
open scoped Topology

variable {q L a R : ℝ} {n : ℕ}

private theorem iter_antitone (hL : 0 < L) (hq : 1 < q) (n : ℕ) :
    Antitone (iterWait L q n) := by
  intro i j hij
  have hx : 0 < L+i := by positivity
  have hxy : L+i ≤ L+j := add_le_add le_rfl (Nat.cast_le.mpr hij)
  have hp := iterFactor_pos hx q n
  exact one_div_le_one_div_of_le (mul_pos hx hp)
    (mul_le_mul hxy (iterFactor_mono hq.le n hx hxy) hp.le (hx.le.trans hxy))

private theorem iter_step (hL : 0 < L) (hq : 1 < q) (n : ℕ) (j : ℕ)
    (hR : (1 + (L+j)⁻¹) ^ (q+n) ≤ R) :
    iterWait L q n j * R⁻¹ ≤ iterWait L q n (j+1) := by
  have hx : 0 < L+j := by positivity
  have hy : 0 < L+j+1 := by positivity
  have he : L+j+1 = (1 + (L+j)⁻¹) * (L+j) := by
    rw [add_mul, one_mul, inv_mul_cancel₀ hx.ne']
  have hD : 1 ≤ 1 + (L+j)⁻¹ := le_add_of_nonneg_right (by positivity)
  rw [iterWait, iterWait, Nat.cast_add, Nat.cast_one, ← add_assoc, ← div_eq_mul_inv, div_div]
  apply one_div_le_one_div_of_le (mul_pos hy (iterFactor_pos hy q n))
  apply (iter_den_scale hq.le n hD hx hy he.le).trans
  rw [mul_comm _ R]
  exact mul_le_mul_of_nonneg_right hR (mul_pos hx (iterFactor_pos hx q n)).le

theorem normalize_iter (ha : 1 < a) (hq : 1 < q) (n : ℕ) :
    ∃ L : ℝ, tower n < L ∧ ∃ D > 0, ∃ S : Shift, 1 < a * S.d ∧
      ∀ j, S.w j = D * iterWait L q n j := by
  obtain ⟨R, hR, hR'⟩ := exists_between ha
  have hR₀ := zero_lt_one.trans hR
  have ht : Tendsto (fun x : ℝ => 1 + x⁻¹) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_add 1
  have hlim := ht.rpow_const (p := q+n) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at hlim
  obtain ⟨L, h⟩ := eventually_atTop.mp ((eventually_gt_atTop (tower n)).and
    (hlim.eventually_le_const hR))
  have hL := (h L le_rfl).1
  have hL₀ := zero_lt_one.trans ((one_le_tower n).trans_lt hL)
  let D := (iterWait L q n 0)⁻¹
  have hD : 0 < D := inv_pos.mpr (iterWait_pos hL₀ q n 0)
  have hstep (j : ℕ) : iterWait L q n j * R⁻¹ ≤ iterWait L q n (j+1) :=
    iter_step hL₀ hq n j (h (L+j) (le_add_of_nonneg_right (Nat.cast_nonneg _))).2
  refine ⟨L, hL, D, hD, {
    w := fun j => D * iterWait L q n j
    d := R⁻¹
    initial := inv_mul_cancel₀ (iterWait_pos hL₀ q n 0).ne'
    positive := fun j => mul_pos hD (iterWait_pos hL₀ q n j)
    decreasing := fun _ _ hij => mul_le_mul_of_nonneg_left (iter_antitone hL₀ hq n hij) hD.le
    step := fun j => (mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left (hstep j) hD.le)
    sums := (iterWait_tail hL hq).1.mul_left D
  }, ?_, fun _ => rfl⟩
  change 1 < a * R⁻¹
  rw [← div_eq_mul_inv, one_lt_div hR₀]
  exact hR'

end Kirchhoff.Sharp.Schedule

