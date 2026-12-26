module

public import Kirchhoff.Sharp.InverseDoubleTail
public import Kirchhoff.Sharp.FarGeometric

@[expose] public section

/-!
# Relative tails for the iterated logarithmic weight

At generation l cut the future at the ceiling of R^l, where
R > 1 is the lower growth bound for the unrounded wait. Relative
to the duration of l, the remaining tail is bounded by a constant
times log(L+l)^q / (L+l)^(q-2), which tends to zero for q > 2.
-/

noncomputable section
namespace Kirchhoff.Sharp.Schedule

open Real Filter Gevrey
open scoped Topology

variable {a q L R D ε : ℝ}

theorem sum_le_shifted {f : ℕ → ℝ} (hf : Summable f)
    (hp : ∀ j, 0 ≤ f j) {n : ℕ} (s : Finset ℕ) (hs : ∀ j ∈ s, n ≤ j) :
    (∑ j ∈ s, f j) ≤ ∑' k : ℕ, f (n+k) := by
  let g := fun j : ℕ => j - n
  have hinj : Set.InjOn g (s : Set ℕ) := by
    intro i hi j hj he
    have hi' := hs i hi
    have hj' := hs j hj
    unfold g at he
    omega
  have ht : Summable (fun k => f (n+k)) := by
    simpa only [Nat.add_comm n] using (summable_nat_add_iff n).mpr hf
  calc
    _ = ∑ k ∈ s.image g, f (n+k) := by
      rw [Finset.sum_image hinj]
      exact Finset.sum_congr rfl fun j hj => (congrArg f (Nat.add_sub_of_le (hs j hj))).symm
    _ ≤ _ := ht.sum_le_tsum _ (fun j _ => hp _)

private theorem tail_ratio {y c : ℝ} (hy : 0 < y) (hc : 0 < c) (C q : ℝ) :
    C * (c * y) ^ (1-q) * (y * log y ^ q) =
      C * c ^ (1-q) * (log y ^ q / y ^ (q-2)) := by
  have he : y ^ (1-q) * y = (y ^ (q-2))⁻¹ := by
    rw [← Real.rpow_add_one hy.ne', show 1-q+1 = -(q-2) by ring, Real.rpow_neg hy.le]
  rw [Real.mul_rpow hc.le hy.le, div_eq_mul_inv, ← he]
  ring

private theorem doubleWait_cutoff (hL : 1 < L) (hq : 2 < q) (hR : 1 < R)
    (hε : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, (∑' k : ℕ, doubleWait L q (⌈R^l⌉₊+k)) ≤
      ε * doubleWait L q l := by
  have hq₁ : 1 < q := by linarith
  have hL₀ := zero_lt_one.trans hL
  have hR₀ := zero_lt_one.trans hR
  obtain ⟨_, _, _, C, hC, htail⟩ := doubleWait_tail hL hq₁
  let c := log R / 2
  have hc : 0 < c := half_pos (Real.log_pos hR)
  have hY : Tendsto (fun l : ℕ => L + l) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have ht := ((isLittleO_log_rpow_rpow_atTop q (sub_pos.mpr hq)).tendsto_div_nhds_zero.comp
    hY).const_mul (C * c ^ (1-q))
  rw [mul_zero] at ht
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop L),
    ht.eventually_le_const hε] with l hl he
  have hx := hL.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) l))
  have hy := zero_lt_one.trans hx
  have hlog := Real.log_pos hx
  have hlow : c * (L+l) ≤ log (L+↑⌈R^l⌉₊) := by
    calc
      _ ≤ log (R^l) := by
        rw [Real.log_pow]
        unfold c
        linarith only [mul_le_mul_of_nonneg_right hl (Real.log_pos hR).le]
      _ ≤ _ := Real.log_le_log (by positivity)
        ((Nat.le_ceil _).trans (le_add_of_nonneg_left hL₀.le))
  apply (htail _).2.trans
  apply (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (mul_pos hc hy) hlow (sub_nonpos.mpr hq₁.le)) hC.le).trans
  rw [doubleWait, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), tail_ratio hy hc]
  exact he

/-- The front of the cutoff costs at most twice the unrounded wait.
The tail estimate is uniform in all finite subsets of the remaining
generations. -/
theorem double_cap {S : Shift} (ha : 1 < a) (hg : 1 < a * S.d) (hL : 1 < L)
    (hq : 2 < q) (hD : 0 < D) (hw : ∀ j, S.w j = D * doubleWait L q j) :
    S.Good a := by
  apply Shift.RelativeTail.good _ ha hg
  apply Shift.RelativeTail.of_eventually ha
  intro ε hε
  refine ⟨2, zero_le_two, ?_⟩
  filter_upwards [doubleWait_cutoff hL hq hg hε] with l hl
  let n : ℕ := ⌈(a * S.d)^l⌉₊
  refine ⟨n, ?_, ?_⟩
  · have h₁ := one_le_pow₀ hg.le (n := l)
    have h₂ : (n:ℝ) < (a * S.d)^l + 1 :=
      Nat.ceil_lt_add_one (zero_le_one.trans h₁)
    linarith only [h₁, h₂, Shift.geometric_floor ha hg l]
  · intro s hs
    have hsum := (doubleWait_tail hL (show 1 < q by linarith)).1
    simp_rw [hw]
    rw [← Finset.mul_sum, mul_left_comm ε]
    exact mul_le_mul_of_nonneg_left
      ((sum_le_shifted hsum (fun j => (doubleWait_pos hL q j).le) s hs).trans hl) hD.le

end Kirchhoff.Sharp.Schedule

