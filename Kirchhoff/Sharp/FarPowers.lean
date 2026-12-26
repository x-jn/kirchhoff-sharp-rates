module

public import Kirchhoff.Sharp.ScheduleSquare
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.Finite

@[expose] public section

/-!
# Sharpness of the exponent in the capped phase test

Any superlinear power gives exactly the same class of profiles. It
suffices to count the generations reaching phase one. Doubling the
scale costs a factor two in this count and gains a factor two to the
power of the exponent on the complementary terms. Finite iteration
suffices for every finite set of generations.

This is a statement about the scalar test for a proof by averaging.
It imposes no restriction on transfers estimated by other methods.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Shift

open Finset Filter Real

/-- Count only indices whose phase has reached one. -/
structure HeavyCount (L : Shift) (a : ℝ) : Prop where
  growth : 1 < a * L.d
  count : ∀ {ε : ℝ}, 0 < ε → ∀ᶠ X : ℝ in atTop, ∀ l : ℕ, ∀ s : Finset ℕ,
    (∀ j ∈ s, 1 ≤ X * a^l * L.w j) → (s.card : ℝ) ≤ ε * (X * a^l * L.w l)

/-- Charge phase to the real power r below one, and one above it. -/
structure PowerCap (L : Shift) (a r : ℝ) : Prop where
  growth : 1 < a * L.d
  cap : ∀ Z : ℝ, 0 ≤ Z → ∀ {δ : ℝ}, 0 < δ →
    ∀ᶠ J : ℝ in atTop, ∀ l : ℕ, ∀ s : Finset ℕ,
      (∑ j ∈ s, min 1 ((Z * J^2 * a^l * L.w j)^r)) ≤ δ * (J^2 * a^l * L.w l)

variable {L : Shift} {a r : ℝ}

theorem PowerCap.heavyCount (h : L.PowerCap a r) (hr : 0 ≤ r) : L.HeavyCount a := by
  refine ⟨h.growth, ?_⟩
  intro ε hε
  filter_upwards [Real.tendsto_sqrt_atTop.eventually (h.cap 1 zero_le_one hε),
    eventually_ge_atTop (0:ℝ)] with X hX h₀ l s hs
  have hv := hX l s
  rw [one_mul, Real.sq_sqrt h₀] at hv
  calc
    _ = ∑ _j ∈ s, (1:ℝ) := by simp
    _ ≤ ∑ j ∈ s, min 1 ((X * a^l * L.w j)^r) :=
      sum_le_sum fun j hj => le_min le_rfl (Real.one_le_rpow (hs j hj) hr)
    _ ≤ _ := hv

private theorem double_cost {x : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) :
    min 1 (x^r) ≤ (if 1 ≤ 2*x then (1:ℝ) else 0) + min 1 ((2*x)^r) / (2:ℝ)^r := by
  split
  · exact (min_le_left ..).trans (le_add_of_nonneg_right (by positivity))
  · rename_i h
    rw [zero_add, min_eq_right (Real.rpow_le_one (by positivity) (le_of_not_ge h) hr),
      Real.mul_rpow zero_le_two hx, mul_div_cancel_left₀ _ (by positivity)]
    exact min_le_right ..

private theorem double_sum (hr : 0 ≤ r) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j)
    (s : Finset ℕ) :
    (∑ j ∈ s, min 1 ((f j)^r)) ≤
      ((s.filter fun j => 1 ≤ 2*f j).card : ℝ) +
      (∑ j ∈ s, min 1 ((2*f j)^r)) / (2:ℝ)^r := by
  apply (sum_le_sum (s := s) fun j _ => double_cost (hf j) hr).trans_eq
  rw [sum_add_distrib, ← sum_filter]
  simp [div_eq_mul_inv, Finset.sum_mul]

private theorem scaled_bound (ha : 0 < a) (hr : 1 < r) {δ Y : ℝ} (hδ : 0 < δ)
    (h : ∀ X ≥ Y, ∀ l : ℕ, ∀ s : Finset ℕ,
      (∀ j ∈ s, 1 ≤ X * a^l * L.w j) →
        (s.card : ℝ) ≤ δ * (1/2 - 1/(2:ℝ)^r) * (X * a^l * L.w l))
    {X : ℝ} (hX : 0 < X) (hY : Y ≤ X) (l : ℕ) (s : Finset ℕ) :
    (∑ j ∈ s, min 1 ((X * a^l * L.w j)^r)) ≤ δ * (X * a^l * L.w l) := by
  have hw := L.positive l
  have hb : ∀ᶠ n : ℕ in atTop, ∀ j ∈ s, 1 ≤ 2^n * X * a^l * L.w j := by
    apply (eventually_all_finset s).mpr
    intro j _
    exact ((((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const
      hX).atTop_mul_const (pow_pos ha l)).atTop_mul_const
        (L.positive j)).eventually (eventually_ge_atTop 1)
  obtain ⟨n,hn⟩ := hb.exists
  clear hb
  induction n generalizing X with
  | zero =>
    simp only [pow_zero, one_mul] at hn
    have he : 1/2 - 1/(2:ℝ)^r ≤ 1 := by
      exact (sub_le_self _ (by positivity)).trans (by norm_num)
    calc
      _ ≤ ∑ _j ∈ s, (1:ℝ) := sum_le_sum fun _ _ => min_le_left ..
      _ = (s.card : ℝ) := by simp
      _ ≤ _ := (h X hY l s hn).trans
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hδ.le he) (by positivity))
  | succ n ih =>
    have hX' := hY.trans (le_mul_of_one_le_left hX.le one_le_two)
    have h₁ := h (2*X) hX' l (s.filter fun j => 1 ≤ 2*(X * a^l * L.w j)) (by
      intro j hj
      simpa only [mul_assoc] using (mem_filter.mp hj).2)
    have h₂ := ih (X := 2*X) (by positivity) hX' (by
      intro j hj
      simpa only [pow_succ, mul_assoc] using hn j hj)
    apply (double_sum (zero_lt_one.trans hr).le (fun j => X * a^l * L.w j)
      (fun j => by have := L.positive j; positivity) s).trans
    simp only [mul_assoc (2:ℝ)] at h₂
    apply (add_le_add h₁ (div_le_div_of_nonneg_right h₂ (by positivity : 0 ≤ (2:ℝ)^r))).trans_eq
    ring

theorem HeavyCount.powerCap (h : L.HeavyCount a) (ha : 1 < a) (hr : 1 < r) :
    L.PowerCap a r := by
  refine ⟨h.growth, ?_⟩
  intro Z hZ δ hδ
  let Q := Z+1
  have hQ : 0 < Q := by unfold Q; positivity
  have ha₀ := zero_lt_one.trans ha
  have ht : (2:ℝ) < 2^r := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt
      (by norm_num : (1:ℝ) < 2) hr
  have he : 0 < δ/Q * (1/2 - 1/(2:ℝ)^r) :=
    mul_pos (by positivity) (sub_pos.mpr (one_div_lt_one_div_of_lt (by norm_num) ht))
  obtain ⟨Y,hY⟩ := eventually_atTop.mp (h.count he)
  have hJ : Tendsto (fun J : ℝ => Q * J^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop hQ
  filter_upwards [hJ.eventually (eventually_ge_atTop Y), eventually_gt_atTop (0:ℝ)]
    with J hY' hJ' l s
  calc
    _ ≤ ∑ j ∈ s, min 1 ((Q * J^2 * a^l * L.w j)^r) := by
      apply sum_le_sum
      intro j _
      have hw := L.positive j
      have hZQ : Z ≤ Q := le_add_of_nonneg_right zero_le_one
      exact min_le_min le_rfl (Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hZQ (sq_nonneg _)) (by positivity)) hw.le)
        (zero_lt_one.trans hr).le)
    _ ≤ δ/Q * (Q * J^2 * a^l * L.w l) :=
      scaled_bound ha₀ hr (by positivity) hY (by positivity) hY' l s
    _ = _ := by rw [mul_assoc Q, mul_assoc Q, ← mul_assoc, div_mul_cancel₀ _ hQ.ne']

theorem powerCap_two_iff : L.PowerCap a 2 ↔ L.Square a := by
  constructor
  · intro h
    refine ⟨h.growth, ?_⟩
    simpa only [Real.rpow_two] using h.cap
  · intro h
    refine ⟨h.growth, ?_⟩
    simpa only [Real.rpow_two] using h.cap

theorem square_iff_heavyCount (ha : 1 < a) : L.Square a ↔ L.HeavyCount a :=
  ⟨fun h => (powerCap_two_iff.mpr h).heavyCount zero_le_two,
    fun h => powerCap_two_iff.mp (h.powerCap ha one_lt_two)⟩

theorem powerCap_iff_square (ha : 1 < a) (hr : 1 < r) : L.PowerCap a r ↔ L.Square a :=
  ⟨fun h => (square_iff_heavyCount ha).mpr (h.heavyCount (zero_lt_one.trans hr).le),
    fun h => ((square_iff_heavyCount ha).mp h).powerCap ha hr⟩

theorem powerCap_one_iff : L.PowerCap a 1 ↔ L.Good a := by
  constructor
  · intro h
    refine ⟨h.growth, ?_⟩
    simpa only [Real.rpow_one] using h.cap
  · intro h
    refine ⟨h.growth, ?_⟩
    simpa only [Real.rpow_one] using h.cap

end Kirchhoff.Gevrey.Shift

#print axioms Kirchhoff.Gevrey.Shift.square_iff_heavyCount
#print axioms Kirchhoff.Gevrey.Shift.powerCap_iff_square
#print axioms Kirchhoff.Gevrey.Shift.powerCap_one_iff
