module

public import Kirchhoff.Gevrey.Shift
public import Kirchhoff.Gevrey.FarSumCost

@[expose] public section

/-!
# A time-tail criterion for passive transport

The capped rotation sum can be replaced by a condition on tails of the
duration sequence alone. A uniform geometric bound on adjacent durations
implies that condition. It also gives a direct estimate for slow modes
which does not need the variation of the observed means.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Shift

open Finset Filter
open scoped Topology

variable {L : Shift} {a R : ℝ} {l K : ℕ} {s : Finset ℕ}

/-- To leave at most ε times the duration of generation l, one can cut
the sequence at an index bounded by a multiple of its unscaled wait. -/
def RelativeTail (L : Shift) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 ≤ B ∧ ∀ l : ℕ, ∃ n : ℕ,
    (n : ℝ) ≤ B * (a^l * L.w l) ∧
    ∀ s : Finset ℕ, (∀ j ∈ s, n ≤ j) → (∑ j ∈ s, L.w j) ≤ ε * L.w l

private theorem front_bound (s : Finset ℕ) (n : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ s.filter (· < n), min 1 (f j)) ≤ (n : ℝ) := by
  have hsub : s.filter (· < n) ⊆ range n :=
    fun _ hj => mem_range.mpr (mem_filter.mp hj).2
  calc
    _ ≤ ∑ _j ∈ s.filter (· < n), (1 : ℝ) := sum_le_sum fun _ _ => min_le_left ..
    _ = ((s.filter (· < n)).card : ℝ) := by simp
    _ ≤ (n : ℝ) := Nat.cast_le.mpr ((card_le_card hsub).trans_eq (card_range n))

theorem RelativeTail.good (h : L.RelativeTail a) (ha : 1 < a)
    (hg : 1 < a * L.d) : L.Good a := by
  refine ⟨hg, ?_⟩
  intro Z hZ δ hδ
  have ha₀ := zero_lt_one.trans ha
  have hd : 0 < δ / 2 := by positivity
  let ε := (δ / 2) / (Z + 1)
  have he : 0 < ε := by unfold ε; positivity
  have hε : Z * ε ≤ δ / 2 := by
    apply (mul_le_mul_of_nonneg_right (show Z ≤ Z+1 by linarith) he.le).trans
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < Z+1)).mp le_rfl
  obtain ⟨B, _, hB⟩ := h ε he
  have ht : Tendsto (fun J : ℝ => J^2) atTop atTop :=
    tendsto_pow_atTop (by decide : 2 ≠ 0)
  filter_upwards [ht.eventually (eventually_ge_atTop (B / (δ / 2)))] with J hJ l s
  obtain ⟨n, hn, htail⟩ := hB l
  have hw := L.positive l
  have hfront : (n : ℝ) ≤ δ / 2 * (J^2 * a^l * L.w l) := by
    apply hn.trans
    apply (mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp hJ)
      (by positivity : 0 ≤ a^l * L.w l)).trans_eq
    ring
  have hback : (∑ j ∈ s.filter (fun j => ¬j < n), min 1 (Z * J^2 * a^l * L.w j)) ≤
      δ / 2 * (J^2 * a^l * L.w l) := by
    calc
      _ ≤ ∑ j ∈ s.filter (fun j => ¬j < n), Z * J^2 * a^l * L.w j :=
        sum_le_sum fun _ _ => min_le_right ..
      _ ≤ (Z * J^2 * a^l) * (ε * L.w l) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (htail _ fun _ hj => le_of_not_gt (mem_filter.mp hj).2) (by positivity)
      _ = Z * ε * (J^2 * a^l * L.w l) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hε (by positivity)
  rw [← sum_filter_add_sum_filter_not s (· < n)]
  apply (add_le_add ((front_bound s n (fun j => Z * J^2 * a^l * L.w j)).trans hfront)
    hback).trans_eq
  ring

theorem Good.relativeTail (h : L.Good a) (ha : 1 < a) : L.RelativeTail a := by
  intro ε he
  obtain ⟨J,hJ,hcap⟩ := ((eventually_gt_atTop (0 : ℝ)).and (h.cap 1 zero_le_one he)).exists
  refine ⟨ε * J^2, by positivity, ?_⟩
  intro l
  have ha₀ := zero_lt_one.trans ha
  let X := J^2 * a^l
  have hX : 0 < X := by unfold X; positivity
  have hsmall : ∃ n : ℕ, X * L.w n < 1 := by
    have hz : Tendsto (fun n => X * L.w n) atTop (𝓝 0) := by
      simpa only [mul_zero] using L.sums.tendsto_atTop_zero.const_mul X
    exact (hz.eventually_lt_const zero_lt_one).exists
  let n := Nat.find hsmall
  have hsum (s : Finset ℕ) : (∑ j ∈ s, min 1 (X * L.w j)) ≤ ε * (X * L.w l) := by
    simpa only [one_mul, X] using hcap l s
  refine ⟨n, ?_, ?_⟩
  · calc
      (n : ℝ) = ∑ _j ∈ range n, (1 : ℝ) := by simp
      _ = ∑ j ∈ range n, min 1 (X * L.w j) := by
        refine sum_congr rfl fun j hj => ?_
        exact (min_eq_left (le_of_not_gt (Nat.find_min hsmall (mem_range.mp hj)))).symm
      _ ≤ ε * (X * L.w l) := hsum _
      _ = _ := by unfold X; ring
  · intro s hs
    apply le_of_mul_le_mul_left _ hX
    rw [Finset.mul_sum]
    calc
      _ = ∑ j ∈ s, min 1 (X * L.w j) := by
        refine sum_congr rfl fun j hj => ?_
        exact (min_eq_right ((mul_le_mul_of_nonneg_left (L.decreasing (hs j hj)) hX.le).trans
          (Nat.find_spec hsmall).le)).symm
      _ ≤ ε * (X * L.w l) := hsum _
      _ = _ := by ring

theorem good_iff_relativeTail (ha : 1 < a) :
    L.Good a ↔ 1 < a * L.d ∧ L.RelativeTail a :=
  ⟨fun h => ⟨h.growth, h.relativeTail ha⟩, fun h => h.2.good ha h.1⟩

private theorem geometric_ratio_pos (hstep : ∀ j, L.w (j+1) ≤ L.w j * R) : 0 < R := by
  simpa only [L.initial, one_mul] using (L.positive (0 + 1)).trans_le (hstep 0)

/-- Geometric decay is uniform from any starting generation, including zero. -/
theorem geometric_shift (hstep : ∀ j, L.w (j+1) ≤ L.w j * R) (l k : ℕ) :
    L.w (l+k) ≤ L.w l * R^k := by
  have h₀ := geometric_ratio_pos hstep
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, pow_succ, ← mul_assoc]
    exact (hstep (l+k)).trans (mul_le_mul_of_nonneg_right ih h₀.le)

/-- Any finite subcollection of the future has the same geometric bound. -/
theorem geometric_tail (hR : R < 1) (hstep : ∀ j, L.w (j+1) ≤ L.w j * R)
    (hs : ∀ j ∈ s, l + K ≤ j) :
    (∑ j ∈ s, L.w j) ≤ L.w l * ((1 - R)⁻¹ * R^K) := by
  have h₀ := geometric_ratio_pos hstep
  have ht := FarSum.shifted_geometric_sum ((one_lt_inv₀ h₀).mpr hR) hs
  simp only [FarSum.geometric, inv_inv] at ht
  calc
    _ ≤ ∑ j ∈ s, L.w l * R^(j-l) := by
      apply sum_le_sum
      intro j hj
      have hl : l ≤ j := (Nat.le_add_right l K).trans (hs j hj)
      exact (congrArg L.w (Nat.add_sub_of_le hl)).symm.le.trans
        (geometric_shift hstep l (j-l))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ht (L.positive l).le

theorem geometric_floor (ha : 1 < a) (hg : 1 < a * L.d) (l : ℕ) :
    (a * L.d)^l ≤ a^l * L.w l := by
  have ha₀ := zero_lt_one.trans ha
  induction l with
  | zero => simp [L.initial]
  | succ l ih =>
    calc
      _ = (a * L.d)^l * (a * L.d) := pow_succ _ _
      _ ≤ a^l * L.w l * (a * L.d) :=
        mul_le_mul_of_nonneg_right ih (zero_lt_one.trans hg).le
      _ = a^(l+1) * (L.w l * L.d) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (L.step l) (by positivity)

/-- A single tail at the first retained index handles every omitted index. -/
theorem RelativeTail.of_eventually (ha : 1 < a)
    (h : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ l : ℕ in atTop, ∃ n : ℕ,
      (n : ℝ) ≤ B * (a^l * L.w l) ∧
      ∀ s : Finset ℕ, (∀ j ∈ s, n ≤ j) → (∑ j ∈ s, L.w j) ≤ ε * L.w l) :
    L.RelativeTail a := by
  intro ε hε
  obtain ⟨B,hB,hB'⟩ := h ε hε
  obtain ⟨k,hk⟩ := eventually_atTop.mp hB'
  obtain ⟨n,_,hn⟩ := hk k le_rfl
  let C := max B ((n : ℝ) / L.w k)
  have hC : B ≤ C := le_max_left ..
  have hC₀ := hB.trans hC
  refine ⟨C, hC₀, ?_⟩
  intro l
  have ha₀ := zero_lt_one.trans ha
  have hw := L.positive l
  rcases le_total k l with hkl | hlk
  · obtain ⟨m,hm,hmt⟩ := hk l hkl
    exact ⟨m, hm.trans (mul_le_mul_of_nonneg_right hC (by positivity)), hmt⟩
  · refine ⟨n, ?_, fun s hs => (hn s hs).trans
      (mul_le_mul_of_nonneg_left (L.decreasing hlk) hε.le)⟩
    apply ((div_le_iff₀ (L.positive k)).mp (show (n : ℝ) / L.w k ≤ C from le_max_right ..)).trans
    exact mul_le_mul_of_nonneg_left
      ((L.decreasing hlk).trans (le_mul_of_one_le_left hw.le (one_le_pow₀ ha.le))) hC₀

/-- In this case the cutoff for a given label l is simply l + K. -/
theorem cap_of_geometric (ha : 1 < a) (hg : 1 < a * L.d) (hR : R < 1)
    (hstep : ∀ j, L.w (j+1) ≤ L.w j * R) : L.Good a := by
  apply RelativeTail.good _ ha hg
  intro ε hε
  have h₀ := geometric_ratio_pos hstep
  have hz : Tendsto (fun k : ℕ => (1-R)⁻¹ * R^k) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one h₀.le hR).const_mul (1-R)⁻¹
  obtain ⟨K,hK⟩ := (hz.eventually_le_const hε).exists
  let B := (K : ℝ) + (a * L.d - 1)⁻¹
  have hg₀ := sub_pos.mpr hg
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨B,hB,?_⟩
  intro l
  refine ⟨l+K, ?_, ?_⟩
  · have hpow := one_add_mul_sub_le_pow (show -1 ≤ a * L.d by linarith) l
    have hB' : 1 ≤ B * (a * L.d - 1) := by
      unfold B
      rw [add_mul, inv_mul_cancel₀ hg₀.ne']
      exact le_add_of_nonneg_left (by positivity)
    have hBK : (K : ℝ) ≤ B := le_add_of_nonneg_right (by positivity)
    rw [Nat.cast_add]
    apply le_trans _ (mul_le_mul_of_nonneg_left (geometric_floor ha hg l) hB)
    apply le_trans _ (mul_le_mul_of_nonneg_left hpow hB)
    linarith only [hBK, mul_le_mul_of_nonneg_left hB' (Nat.cast_nonneg (α := ℝ) l)]
  · intro s hs
    apply (geometric_tail hR hstep hs).trans
    rw [mul_comm ε]
    exact mul_le_mul_of_nonneg_left hK (L.positive l).le

/-- Direct rotation cost. The frequency and duration upper bounds cover
the integer embedding and partial paths. The right side is relative to
the label's own wait, uniformly in the cutoff. -/
theorem direct_future {W J C : ℝ} {H ρ : ℕ → ℝ}
    (ha : 1 < a) (hR : R < 1) (hstep : ∀ j, L.w (j+1) ≤ L.w j * R)
    (hW : 0 ≤ W) (hc : FarSum.Clock a J C L.w H)
    (hs : ∀ j ∈ s, l + K ≤ j) (hρ : ∀ j ∈ s, ρ j ≤ FarSum.freq a W l j) :
    (∑ j ∈ s, ρ j * H j) ≤ W * C * ((1 - R)⁻¹ * R^K) * H l := by
  have ha₀ := zero_lt_one.trans ha
  have h₀ := geometric_ratio_pos hstep
  have hC := hc.C_pos
  have h₁ := sub_pos.mpr hR
  calc
    _ ≤ ∑ j ∈ s, W * C * J^2 * a^l * L.w j := by
      apply sum_le_sum
      intro j hj
      have hl := (Nat.le_add_right l K).trans (hs j hj)
      have hw := L.positive j
      have hH : 0 ≤ H j := le_trans (by positivity) (hc.lower j)
      calc
        _ ≤ FarSum.freq a W l j * (C * J^2 * a^j * L.w j) :=
          mul_le_mul (hρ j hj) (hc.upper j) hH (FarSum.freq_nonneg ha₀ hW _ _)
        _ = W * C * J^2 * ((a⁻¹)^(j-l) * a^j) * L.w j := by unfold FarSum.freq; ring
        _ = _ := by rw [FarSum.shift_power ha₀ hl]
    _ ≤ W * C * J^2 * a^l * (L.w l * ((1 - R)⁻¹ * R^K)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (geometric_tail hR hstep hs) (by positivity)
    _ = W * C * ((1 - R)⁻¹ * R^K) * (J^2 * a^l * L.w l) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hc.lower l) (by positivity)

end Kirchhoff.Gevrey.Shift

#print axioms Kirchhoff.Gevrey.Shift.good_iff_relativeTail
#print axioms Kirchhoff.Gevrey.Shift.RelativeTail.of_eventually
#print axioms Kirchhoff.Gevrey.Shift.cap_of_geometric
#print axioms Kirchhoff.Gevrey.Shift.direct_future
