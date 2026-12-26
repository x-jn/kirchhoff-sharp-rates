module

public import Kirchhoff.Sharp.FarPeriod
public import Kirchhoff.Sharp.ScheduleSquare

@[expose] public section

/-!
# Summing the costs on successive light periods

The first-order period errors have a geometric part and a telescoping
part. Their sum, and the variation of the reference stiffness, are bounded
independently of the length of the observed path.
-/

noncomputable section
namespace Kirchhoff.Gevrey.FarBlock

open Finset Averaging Filter

variable {a J W Z Y M d C ε : ℝ} {L : Shift} {N P j l k n : ℕ}
  {w : ℕ → ℕ} {U : ℕ → Arc} {T I : ℕ → ℝ}

def beginAt (j P i : ℕ) := j + i * P

@[simp] theorem beginAt_zero (j P : ℕ) : beginAt j P 0 = j := by simp [beginAt]

theorem beginAt_succ (j P i : ℕ) : beginAt j P (i+1) = beginAt j P i + P := by
  rw [beginAt, beginAt, Nat.succ_mul, Nat.add_assoc]

theorem beginAt_strict (j : ℕ) (hp : 0 < P) : StrictMono (beginAt j P) :=
  fun _ _ hi => Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hi hp) j

theorem beginAt_ge (j P i : ℕ) : j ≤ beginAt j P i := Nat.le_add_right ..

theorem beginAt_end (hp : 0 < P) (hj : beginAt j P (n+1) ≤ N) (hk : k ≤ n) :
    beginAt j P k + P ≤ N := by
  rw [← beginAt_succ]
  exact ((beginAt_strict j hp).monotone (Nat.succ_le_succ hk)).trans hj

theorem variation_sum_le (hg : 1 < a * L.d) (hp : 0 < P) (j n : ℕ) :
    (∑ i ∈ range n, amplitude a L (beginAt j P i)) ≤ ∑' i, amplitude a L i := by
  have ht := (amplitude_summable hg).sum_le_tsum ((range n).image (beginAt j P))
    (fun i _ => (amplitude_pos hg i).le)
  rwa [sum_image (beginAt_strict j hp).injective.injOn] at ht

theorem fluctuation_sum_le (ha : 1 < a) (hp : 0 < P) (hl : l ≤ j)
    (hlight : J^2 * a^l * L.w j ≤ 1) (n : ℕ) :
    (∑ i ∈ range n, fluctuation a J L l P (beginAt j P i)) ≤ FarSum.geometric a + 1 := by
  have ha₀ := zero_lt_one.trans ha
  have h₀ : (∑ i ∈ range n, (a⁻¹)^(beginAt j P i-l)) ≤ FarSum.geometric a := by
    have hs : ∀ i ∈ (range n).image (beginAt j P), l+0 ≤ i := by
      intro i hi
      obtain ⟨r,_,rfl⟩ := mem_image.mp hi
      exact hl.trans (beginAt_ge ..)
    have hg := FarSum.shifted_geometric_sum ha hs
    rwa [sum_image (beginAt_strict j hp).injective.injOn, pow_zero, mul_one] at hg
  have h₁ : (∑ i ∈ range n, (L.w (beginAt j P i) - L.w (beginAt j P i+P))) =
      L.w j - L.w (beginAt j P n) := by
    clear h₀
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih, beginAt_succ]; ring
  unfold fluctuation
  rw [sum_add_distrib, ← Finset.mul_sum, h₁]
  exact add_le_add h₀ ((mul_le_mul_of_nonneg_left
    (sub_le_self _ (L.positive _).le) (by positivity : 0 ≤ J^2 * a^l)).trans hlight)

theorem Recurrent.variation_le (h : Recurrent P N w T I (amplitude a L) C)
    (hr : Readings N w T I M d) (ha : 1 < a) (hg : 1 < a * L.d) (hp : 0 < P)
    (hC : 0 ≤ C) (hj₀ : 0 < j) (hj : beginAt j P (n+1) ≤ N) :
    variation (fun i => reference a w T I P (beginAt j P i)) n ≤
      slope a M d C P * ∑' i, amplitude a L i := by
  have hs : 0 ≤ slope a M d C P := by
    have ha₀ := zero_lt_one.trans ha
    have hm := hr.positive
    have hd := hr.pos
    unfold slope
    positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left (variation_sum_le hg hp j n) hs)
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i hi
  dsimp only
  rw [beginAt_succ]
  apply h.reference_drift hr ha hp hC (amplitude_decreasing hg) (hj₀.trans_le (beginAt_ge ..))
  rw [← beginAt_succ]
  exact beginAt_end hp hj (mem_range.mp hi)

/-- A finite-subset version of the squared test at a given scale. -/
def Small (a J ε : ℝ) (L : Shift) : Prop :=
  ∀ l : ℕ, ∀ s : Finset ℕ, (∑ i ∈ s, min 1 ((J^2 * a^l * L.w i)^2)) ≤
    ε * (J^2 * a^l * L.w l)

theorem eventually_small (h : L.Square a) (he : 0 < ε) :
    ∀ᶠ J : ℝ in atTop, Small a J ε L := by
  filter_upwards [h.cap 1 zero_le_one he] with J hJ l s
  simpa only [one_mul] using hJ l s

theorem Small.sum_le (h : Small a J ε L) (ha : 1 < a) (hp : 0 < P)
    (hlight : J^2 * a^l * L.w j ≤ 1) (n : ℕ) :
    (∑ i ∈ range n, (J^2 * a^l * L.w (beginAt j P i))^2) ≤
      ε * (J^2 * a^l * L.w l) := by
  have ha₀ := zero_lt_one.trans ha
  have hs := h l ((range n).image (beginAt j P))
  rw [sum_image (beginAt_strict j hp).injective.injOn] at hs
  apply le_trans _ hs
  apply sum_le_sum
  intro i _
  have hw := L.positive (beginAt j P i)
  have hh := (mul_le_mul_of_nonneg_left (L.decreasing (beginAt_ge j P i))
    (by positivity : 0 ≤ J^2 * a^l)).trans hlight
  exact le_min ((pow_le_pow_left₀ (by positivity) hh 2).trans_eq (one_pow 2)) le_rfl

theorem InUnits.time_sum_le (hu : InUnits a Y N w U) (hc : Clock a J W Z Y L N l w)
    (hr : Readings N w (elapsed U) (integral U) M d) (h : Connected M N w U)
    (hp : 0 < P) (hl : l ≤ j) (hj : beginAt j P (n+1) ≤ N)
    (hlight : J^2 * a^l * L.w j ≤ 1) (hs : Small a J ε L) :
    (∑ i ∈ range (n+1), blockTime (piece w U (beginAt j P i))
      (last w P (beginAt j P i)+1) ^ 2) ≤
      timeFactor a W Z M P ^ 2 * (ε * (J^2 * a^l * L.w l)) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (hs.sum_le hc.growth hp hlight (n+1))
    (sq_nonneg (timeFactor a W Z M P)))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i hi
  have hend := beginAt_end hp hj (Nat.le_of_lt_succ (mem_range.mp hi))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (Block.time_nonneg (h.chain hp hend))
    (hu.time_le hc hr (hl.trans (beginAt_ge ..)) hp hend) 2

theorem InUnits.offset_sum_le (hu : InUnits a Y N w U) (hc : Clock a J W Z Y L N l w)
    (hr : Readings N w (elapsed U) (integral U) M d)
    (hp : 0 < P) (hl : l ≤ j) (hj : beginAt j P (n+1) ≤ N)
    (hlight : J^2 * a^l * L.w j ≤ 1) :
    (∑ i ∈ range (n+1), |blockOffset (piece w U (beginAt j P i))
      (reference a w (elapsed U) (integral U) P (beginAt j P i))
      (last w P (beginAt j P i)+1)|) ≤
      (M+1) * costFactor a W Z M P * (FarSum.geometric a + 1) := by
  have hh := mul_nonneg (add_nonneg hr.positive.le zero_le_one)
    (costFactor_nonneg hc.growth hc.window hc.major M P)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (fluctuation_sum_le hc.growth hp hl hlight (n+1)) hh)
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i hi
  exact hu.offset_le hc hr (hl.trans (beginAt_ge ..)) hp
    (beginAt_end hp hj (Nat.le_of_lt_succ (mem_range.mp hi)))

def fixedCost (a W Z M d C : ℝ) (L : Shift) (P : ℕ) :=
  2 * M + 4 * M * ((M+1) * costFactor a W Z M P * (FarSum.geometric a + 1)) +
    M * (slope a M d C P * ∑' i, amplitude a L i)

def phaseCost (a W Z M : ℝ) (P : ℕ) :=
  40 * M ^ 5 * timeFactor a W Z M P ^ 2

/-- Complete periods, with no fixed loss at a join of two successive
periods. The first and last terms on the right concern one arc each. -/
theorem Connected.complete (h : Connected M N w U) (hu : InUnits a Y N w U)
    (hc : Clock a J W Z Y L N l w) (hr : Readings N w (elapsed U) (integral U) M d)
    (ht : Recurrent P N w (elapsed U) (integral U) (amplitude a L) C) (hC : 0 ≤ C)
    (hp : 0 < P) (hj₀ : 0 < j) (hl : l ≤ j) (hj : beginAt j P (n+1) ≤ N)
    (hlight : J^2 * a^l * L.w j ≤ 1) (hs : Small a J ε L) :
    Distortion (fixedCost a W Z M d C L P +
      phaseCost a W Z M P * (ε * (J^2 * a^l * L.w l)))
      ((U (MeanTransfer.Path.cut w j)).S 0)
      ((U (MeanTransfer.Path.cut w (beginAt j P (n+1)) - 1)).S
        (U (MeanTransfer.Path.cut w (beginAt j P (n+1)) - 1)).T) := by
  let A := fun i => piece w U (beginAt j P i)
  let m := fun i => last w P (beginAt j P i)
  let B := fun i => reference a w (elapsed U) (integral U) P (beginAt j P i)
  have ha : ∀ i ≤ n, Chain M (A i) (m i) :=
    fun _ hi => h.chain hp (beginAt_end hp hj hi)
  have hb : ∀ i ≤ n, Admissible M (B i) :=
    fun _ hi => hr.admissible hc.growth hp (beginAt_end hp hj hi)
  have hk : ∀ i < n, ∀ b, (A i (m i)).E b (A i (m i)).T = (A (i+1) 0).E b 0 := by
    intro i hi b
    have hend := ((beginAt_strict j hp) (Nat.succ_lt_succ hi)).trans_le hj
    unfold A m
    rw [beginAt_succ] at hend ⊢
    exact h.link hp hend b
  have he := block_product_le ha hk hb (hu.time_sum_le hc hr h hp hl hj hlight hs)
    (hu.offset_sum_le hc hr hp hl hj hlight)
    (ht.variation_le hr hc.growth hc.ratio hp hC hj₀ hj)
  have hlast : MeanTransfer.Path.cut w (beginAt j P (n+1)) - 1 =
      MeanTransfer.Path.cut w (beginAt j P n) + m n := by
    rw [beginAt_succ, ← last_eq w hp, Nat.add_sub_cancel]
  unfold A piece at he
  rw [beginAt_zero, Nat.add_zero] at he
  rw [hlast, fixedCost, phaseCost]
  convert he using 1
  ring

end Kirchhoff.Gevrey.FarBlock

#print axioms Kirchhoff.Gevrey.FarBlock.Connected.complete
