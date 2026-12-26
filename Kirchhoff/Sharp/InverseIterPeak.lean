module

public import Kirchhoff.Sharp.InverseIterBridge

@[expose] public section

/-!
# Grid inequalities at arbitrary finite logarithmic depth

The lower bound at a geometric grid scale propagates to each adjacent
time interval with a common multiplicative constant. All logarithms
in the conclusion are evaluated above their positive thresholds.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter
open scoped Topology

variable {d : ℕ} {a q A L T : ℝ} {F : ℕ → ℝ} {Y : ℝ → ℝ}

theorem iter_log_mono {x y : ℝ} (hx : tower d < x) (hxy : x ≤ y) :
    log^[d] x ≤ log^[d] y := by
  induction d generalizing x y with
  | zero => exact hxy
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (tower_step hx).2
      (log_le_log ((one_pos.trans_le (one_le_tower _)).trans hx) hxy)

private theorem grid_moment (ha : 1 < a) (hq : 1 < q) (hA : 0 < A)
    (hc : Comparable atTop F (fun j => (logFloor^[d] (L + (j:ℝ))) ^ (1-q))) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop, ∀ h z : ℝ, F (n+1) ≤ h → A*a^n ≤ z →
      tower (d+1) < z ∧ c * h ^ (-1 / (q-1)) ≤ log^[d+1] z := by
  have ha' := one_pos.trans ha
  have hj := tendsto_add_atTop_nat 1
  have hx := tendsto_pow_atTop_atTop_of_one_lt ha
  have hz : Comparable atTop (fun n : ℕ => A*a^n) (fun n => (a^(n+1))^(1:ℝ)) := by
    refine ⟨A/a, by positivity, A/a, by positivity, Eventually.of_forall fun n => ?_⟩
    simp only [Real.rpow_one, pow_succ, show A/a * (a^n*a) = A*a^n by field_simp, le_refl, and_self]
  have hclock := iter_clock_of_shift ha hj (hc.comp hj)
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < F (n+1) := by
    apply hclock.pos
    filter_upwards [(iterated_log_tendsto (hx.comp hj) (d+1)).eventually
      (eventually_gt_atTop 0)] with n hn
    exact Real.rpow_pos_of_pos hn _
  obtain ⟨c, hc₀, C, _, hb⟩ := iterated_clock_moment d hq (hx.comp hj) one_pos hclock hz
  have he : -1 / (q-1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (sub_nonneg.mpr hq.le)
  refine ⟨c, hc₀, ?_⟩
  filter_upwards [hb, hpos, (hx.const_mul_atTop hA).eventually
    (eventually_gt_atTop (tower (d+1)))] with n hn hp h₁ h z hh hz'
  exact ⟨h₁.trans_le hz', (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hp hh he) hc₀.le).trans
      (hn.1.trans (iter_log_mono h₁ hz'))⟩

theorem iter_grid_peaks (ha : 1 < a) (hq : 1 < q) (hA : 0 < A)
    (hc : Comparable atTop F (fun j => (logFloor^[d] (L + (j:ℝ))) ^ (1-q)))
    (ht : Tendsto F atTop (𝓝 0))
    (hpeak : ∃ᶠ n : ℕ in atTop, ∃ h ∈ Ioo 0 T, F (n+1) < h ∧ h < F n ∧ A*a^n < Y h) :
    ∃ c > 0, ∃ᶠ h in 𝓝[>] (0:ℝ), h < T ∧ tower (d+1) < Y h ∧
      c * h ^ (-1 / (q-1)) ≤ log^[d+1] (Y h) := by
  obtain ⟨c, hc₀, hb⟩ := grid_moment ha hq hA hc
  refine ⟨c, hc₀, fun hbad => ?_⟩
  obtain ⟨δ, hδ, hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hbad
  obtain ⟨n, ⟨h, hh, hl, hu, hy⟩, hn, hn'⟩ :=
    (hpeak.and_eventually (hb.and (ht.eventually_lt_const hδ))).exists
  exact hd (show h ∈ Ioo 0 δ from ⟨hh.1, hu.trans hn'⟩) ⟨hh.2, hn h _ hl.le hy.le⟩

theorem iter_grid_eventually (ha : 1 < a) (hq : 1 < q) (hA : 0 < A)
    (hT : 0 < T) (hc : Comparable atTop F (fun j => (logFloor^[d] (L + (j:ℝ))) ^ (1-q)))
    (ht : Tendsto F atTop (𝓝 0))
    (hbar : ∀ᶠ n : ℕ in atTop, ∀ h ∈ Ioc 0 T, h < F n → A*a^n ≤ Y h) :
    ∃ c > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), tower (d+1) < Y h ∧
      c * h ^ (-1 / (q-1)) ≤ log^[d+1] (Y h) := by
  obtain ⟨c, hc₀, hb⟩ := grid_moment ha hq hA hc
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hb.and hbar)
  have hm : Tendsto (fun n : ℕ => L + (n:ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have hp : ∀ᶠ n in atTop, 0 < F n := by
    apply hc.pos
    filter_upwards [hm.eventually (eventually_gt_atTop (tower d))] with n hn
    rw [iter_floor_eq hn]
    exact Real.rpow_pos_of_pos (one_pos.trans (iter_log_one_lt hn)) _
  obtain ⟨n, hn, hn'⟩ := ((eventually_ge_atTop N).and hp).exists
  refine ⟨c, hc₀, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hn', Ioc_mem_nhdsGT hT] with h hh hh'
  by_contra hbad
  have hlt (k : ℕ) (hk : n ≤ k) : h < F k := by
    induction k, hk using Nat.le_induction with
    | base => exact hh.2
    | succ k hk ih =>
      obtain ⟨hm₁, hm₂⟩ := hN k (hn.trans hk)
      exact lt_of_not_ge fun he => hbad (hm₁ h (Y h) he (hm₂ h hh' ih))
  obtain ⟨k,hk,hk'⟩ := ((eventually_ge_atTop n).and (ht.eventually_lt_const hh.1)).exists
  exact hk'.not_ge (hlt k hk).le

#print axioms iter_grid_peaks
#print axioms iter_grid_eventually

end Kirchhoff.Sharp
