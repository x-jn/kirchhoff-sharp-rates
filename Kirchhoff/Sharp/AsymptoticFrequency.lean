module

public import Kirchhoff.Sharp.NecessaryClock

@[expose] public section

/-!
# Instantaneous peaks on the necessary time scale

For each sufficiently large geometric cutoff the integral clock gives
a lower bound at one specified time. Subtracting a smaller barrier yields
a sequence tending to infinity. On every increasing step the mean value
theorem locates a large instantaneous norm in the corresponding time window.
This argument needs no regular variation or doubling of the spectral weight.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {X : Flow} {T r a x₀ κ A : ℝ} {φ : ℝ → ℝ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

def gridTail (φ : ℝ → ℝ) (a : ℝ) (n : ℕ) : ℝ :=
  ∑' j : ℕ, φ (a^(j+n)) / a^(j+n)

theorem gridTail_tendsto (φ : ℝ → ℝ) (a : ℝ) :
    Tendsto (gridTail φ a) atTop (𝓝 0) :=
  tendsto_sum_nat_add (fun n : ℕ => φ (a^n) / a^n)

theorem gridTail_step (hs : Summable (fun k : ℕ => φ (a^k) / a^k)) (n : ℕ) :
    gridTail φ a n = φ (a^n) / a^n + gridTail φ a (n+1) := by
  have h := ((summable_nat_add_iff n).mpr hs).tsum_eq_zero_add
  simpa only [gridTail, Nat.zero_add, Nat.add_assoc, Nat.add_comm 1 n] using h

theorem gridTail_pos (hs : Summable (fun k : ℕ => φ (a^k) / a^k))
    (ha : 1 < a) (hp : 0 < φ x₀) (hm : MonotoneOn φ (Ici x₀))
    {n : ℕ} (hn : x₀ ≤ a^n) : 0 < gridTail φ a n := by
  have ha' := zero_lt_one.trans ha
  have he (j : ℕ) : 0 < φ (a^(j+n)) / a^(j+n) := by
    have h := hn.trans (pow_le_pow_right₀ ha.le (Nat.le_add_left n j))
    exact div_pos (hp.trans_le (hm le_rfl h h)) (pow_pos ha' _)
  exact (he 0).trans_le (((summable_nat_add_iff n).mpr hs).le_tsum 0 (fun j _ => (he j).le))

theorem increasing_steps {F : ℕ → ℝ} (ht : Tendsto F atTop atTop) :
    ∃ᶠ n in atTop, F n < F (n+1) := by
  by_contra hn
  obtain ⟨N,hN⟩ := eventually_atTop.mp (not_frequently.mp hn)
  have h (n : ℕ) (hn : N ≤ n) : F n ≤ F N := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n h ih => exact (le_of_not_gt (hN n h)).trans ih
  obtain ⟨n,hn,hlt⟩ := ((eventually_ge_atTop N).and (ht.eventually (eventually_gt_atTop (F N)))).exists
  exact (h n hn).not_gt hlt

theorem peak_of_increase (hv : X.Valid T) {g h C : ℝ}
    (hg : 0 < g) (hgh : g < h) (hh : h < T)
    (hd : C^2 * (h-g) < X.F (T-g) - X.F (T-h)) :
    ∃ v ∈ Ioo 0 T, g < v ∧ v < h ∧ C < X.M (T-v) := by
  have h₀ := sub_pos.mpr hh
  have hab := sub_lt_sub_left hgh T
  have hb := sub_lt_self T hg
  have hD (z : ℝ) (hz : z ∈ Icc (T-h) (T-g)) : HasDerivAt X.F (X.M2 z) z :=
    (hv.F_deriv ⟨h₀.le.trans hz.1, hz.2.trans_lt hb⟩).hasDerivAt
      (Ici_mem_nhds (h₀.trans_le hz.1))
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope X.F X.M2 hab
    (fun z hz => (hD z hz).continuousAt.continuousWithinAt)
    (fun z hz => hD z (Ioo_subset_Icc_self hz))
  have ht' : t ∈ Ico 0 T := ⟨(h₀.trans ht.1).le, ht.2.trans hb⟩
  refine ⟨T-t, ⟨sub_pos.mpr ht'.2, sub_lt_self _ (h₀.trans ht.1)⟩,
    by linarith only [ht.2], by linarith only [ht.1], ?_⟩
  rw [sub_sub_cancel]
  apply lt_of_pow_lt_pow_left₀ 2 (show 0 ≤ X.M t from Real.sqrt_nonneg _)
  rw [hv.sq ht', he, lt_div_iff₀ (sub_pos.mpr hab), show T-g-(T-h) = h-g by ring]
  exact hd

private theorem peak_budget (hs : Summable (fun k : ℕ => φ (a^k) / a^k))
    (ha : 1 < a) (hp : 0 < φ x₀) (hm : MonotoneOn φ (Ici x₀))
    {n : ℕ} (hn : x₀ ≤ a^n) {B : ℝ} (hB : 0 < B) (hA : κ*A^2 < B*(a-1)) :
    (A*a^n)^2 * (κ * gridTail φ a n - κ * gridTail φ a (n+1)) ≤
      B * a^(n+1) * φ (a^(n+1)) - B * a^n * φ (a^n) := by
  have ha' := zero_lt_one.trans ha
  have h₁ := hp.trans_le (hm le_rfl hn hn)
  have h₂ := pow_le_pow_right₀ ha.le (Nat.le_succ n)
  rw [gridTail_step hs n, mul_add, add_sub_cancel_right]
  calc
    _ = κ * A^2 * (a^n * φ (a^n)) := by field_simp
    _ ≤ B*(a-1) * (a^n * φ (a^n)) := mul_le_mul_of_nonneg_right hA.le (by positivity)
    _ = B * a^(n+1) * φ (a^n) - B * a^n * φ (a^n) := by rw [pow_succ]; ring
    _ ≤ _ := sub_le_sub (mul_le_mul_of_nonneg_left (hm hn (hn.trans h₂) h₂) (by positivity)) le_rfl


/-- The discrete spectral clock contains infinitely many short intervals
on which the instantaneous energy norm exceeds the corresponding frequency
scale. Both constants can be fixed in advance under the indicated strict
inequalities. All time stamps lie strictly inside the physical strip. -/
theorem geometric_peaks (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hr : 0 < r) (hw : Data φ r u₀ u₁) (hb : unbounded T u)
    (hp : 0 < φ x₀) (hm : MonotoneOn φ (Ici x₀)) (ha : 1 < a)
    (hκ : 0 < κ) (hκ' : κ < (1-1/a)*r/(doubledEnergy u 0+1))
    (hA : 0 < A) (hA' : κ*A^2 < r/(2*a)*(a-1)) :
    Summable (fun k : ℕ => φ (a^k) / a^k) ∧
      ∃ᶠ n : ℕ in atTop, ∃ h ∈ Ioo 0 T, κ * gridTail φ a (n+1) < h ∧
        h < κ * gridTail φ a n ∧ A * a^n < M u (T-h) := by
  let X := Flow.physical T u
  have hv : X.Valid T := valid hu hT
  have ha' := zero_lt_one.trans ha
  have ht := tendsto_pow_atTop_atTop_of_one_lt ha
  have hc := ht.eventually (geometric_clock hu hT hr hw hb hp hm ha).2
  simp only [← pow_add] at hc
  have hs : Summable (fun k : ℕ => φ (a^k) / a^k) := by
    obtain ⟨n,hn,_⟩ := hc.exists
    exact (summable_nat_add_iff n).mp hn
  have hτ : ∀ᶠ n in atTop, κ * gridTail φ a n < T := by
    have h := (gridTail_tendsto φ a).const_mul κ
    rw [mul_zero] at h
    exact h.eventually_lt_const hT
  obtain ⟨B,hB,hB'⟩ := exists_between ((div_lt_iff₀ (sub_pos.mpr ha)).mpr hA')
  have hB₀ : 0 < B := lt_trans (by positivity) hB
  let D (n : ℕ) := X.F (T - κ * gridTail φ a n) - B * a^n * φ (a^n)
  have hD : Tendsto D atTop atTop := by
    have hC := mul_pos (sub_pos.mpr hB') hp
    refine tendsto_atTop_mono' _ ?_ (ht.const_mul_atTop hC)
    filter_upwards [hc, hτ, ht.eventually (eventually_ge_atTop x₀)] with n hn hn' hn₀
    have hpos := gridTail_pos hs ha hp hm hn₀
    have hF : r/(2*a) * a^n * φ (a^n) < X.F (T - κ * gridTail φ a n) := by
      by_contra! hle
      exact (mul_lt_mul_of_pos_right hκ' hpos).not_ge
        (hn.2 _ ⟨mul_pos hκ hpos, hn'.le⟩ hle)
    have hcomp := mul_le_mul_of_nonneg_left (hm le_rfl hn₀ hn₀)
      (mul_pos (sub_pos.mpr hB') (pow_pos ha' n)).le
    unfold D
    linarith only [hcomp, hF]
  refine ⟨hs, ((increasing_steps hD).and_eventually
    (hτ.and (ht.eventually (eventually_ge_atTop x₀)))).mono ?_⟩
  rintro n ⟨hinc, hτn, hn⟩
  have hp₁ := hp.trans_le (hm le_rfl hn hn)
  have hpos := gridTail_pos hs ha hp hm (hn.trans (pow_le_pow_right₀ ha.le (Nat.le_succ n)))
  have hstep : gridTail φ a (n+1) < gridTail φ a n := by
    rw [gridTail_step hs n]
    exact lt_add_of_pos_left _ (div_pos hp₁ (pow_pos ha' n))
  apply peak_of_increase hv (mul_pos hκ hpos) (mul_lt_mul_of_pos_left hstep hκ) hτn
  apply (peak_budget hs ha hp hm hn hB₀ ((div_lt_iff₀ (sub_pos.mpr ha)).mp hB)).trans_lt
  unfold D at hinc
  linarith only [hinc]

#print axioms geometric_peaks

end Kirchhoff.Sharp

