module

public import Kirchhoff.Sharp.InverseDouble

@[expose] public section

/-!
# Lower bounds from a double-logarithmic time grid

A value larger than a fixed multiple of a^n on the interval bounded
by two consecutive grid times has the required double logarithm. The
existence of peaks in infinitely many intervals gives a frequent bound.
A lower bound on every sufficiently late interval gives an eventual one.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter
open scoped Topology

variable {a q A L T : ℝ} {F : ℕ → ℝ} {Y : ℝ → ℝ}

private theorem grid_moment (ha : 1 < a) (hq : 1 < q) (hA : 0 < A)
    (hc : Comparable atTop F (fun j => log (L + (j:ℝ)) ^ (1-q))) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop, ∀ h z : ℝ, F (n+1) ≤ h → A*a^n ≤ z →
      1 < z ∧ c * h ^ (-1 / (q-1)) ≤ log (log z) := by
  have ha' := one_pos.trans ha
  have hj := tendsto_add_atTop_nat 1
  have hx := tendsto_pow_atTop_atTop_of_one_lt ha
  have hz : Comparable atTop (fun n : ℕ => A*a^n) (fun n => (a^(n+1))^(1:ℝ)) := by
    refine ⟨A/a, by positivity, A/a, by positivity, Eventually.of_forall fun n => ?_⟩
    simp only [Real.rpow_one, pow_succ, show A/a * (a^n*a) = A*a^n by field_simp, le_refl, and_self]
  have hclock := double_clock_of_shift ha hj (hc.comp hj)
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < F (n+1) := by
    apply hclock.pos
    filter_upwards [(iterated_log_tendsto (hx.comp hj) 2).eventually
      (eventually_gt_atTop 0)] with n hn
    exact Real.rpow_pos_of_pos hn _
  obtain ⟨c, hc₀, C, _, hb⟩ := double_clock_moment hq (hx.comp hj) one_pos hclock hz
  have he : -1 / (q-1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (sub_nonneg.mpr hq.le)
  refine ⟨c, hc₀, ?_⟩
  filter_upwards [hb, hpos, (hx.const_mul_atTop hA).eventually (eventually_gt_atTop 1)]
    with n hn hp h₁ h z hh hz'
  refine ⟨h₁.trans_le hz', (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hp hh he) hc₀.le).trans ?_⟩
  exact hn.1.trans (log_le_log (log_pos h₁) (log_le_log (one_pos.trans h₁) hz'))

private theorem grid_bracket (ht : Tendsto F atTop (𝓝 0)) {N : ℕ} {h : ℝ}
    (hh : 0 < h) (hN : h < F N) :
    ∃ n ≥ N, F (n+1) ≤ h ∧ h < F n := by
  classical
  have hex : ∃ n : ℕ, N ≤ n ∧ F (n+1) ≤ h :=
    ((eventually_ge_atTop N).and
      (((ht.comp (tendsto_add_atTop_nat 1)).eventually_lt_const hh).mono fun _ hz => hz.le)).exists
  let n := Nat.find hex
  have hn : N ≤ n ∧ F (n+1) ≤ h := Nat.find_spec hex
  refine ⟨n, hn.1, hn.2, ?_⟩
  rcases hn.1.eq_or_lt with he | he
  · rwa [← he]
  by_contra! hle
  have hk : n ≤ n-1 := Nat.find_min' hex ⟨by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩
  omega

theorem double_grid_peaks (ha : 1 < a) (hq : 1 < q) (hA : 0 < A)
    (hc : Comparable atTop F (fun j => log (L + (j:ℝ)) ^ (1-q)))
    (ht : Tendsto F atTop (𝓝 0))
    (hpeak : ∃ᶠ n : ℕ in atTop, ∃ h ∈ Ioo 0 T, F (n+1) < h ∧ h < F n ∧ A*a^n < Y h) :
    ∃ c > 0, ∃ᶠ h in 𝓝[>] (0:ℝ), h < T ∧ 1 < Y h ∧
      c * h ^ (-1 / (q-1)) ≤ log (log (Y h)) := by
  obtain ⟨c, hc₀, hb⟩ := grid_moment ha hq hA hc
  refine ⟨c, hc₀, fun hbad => ?_⟩
  obtain ⟨δ, hδ, hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hbad
  obtain ⟨n, ⟨h, hh, hl, hu, hy⟩, hn, hn'⟩ :=
    (hpeak.and_eventually (hb.and (ht.eventually_lt_const hδ))).exists
  exact hd (show h ∈ Ioo 0 δ from ⟨hh.1, hu.trans hn'⟩) ⟨hh.2, hn h _ hl.le hy.le⟩

theorem double_grid_eventually (ha : 1 < a) (hq : 1 < q) (hA : 0 < A)
    (hT : 0 < T) (hc : Comparable atTop F (fun j => log (L + (j:ℝ)) ^ (1-q)))
    (ht : Tendsto F atTop (𝓝 0))
    (hbar : ∀ᶠ n : ℕ in atTop, ∀ h ∈ Ioc 0 T, h < F n → A*a^n ≤ Y h) :
    ∃ c > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), 1 < Y h ∧ c * h ^ (-1 / (q-1)) ≤ log (log (Y h)) := by
  obtain ⟨c, hc₀, hb⟩ := grid_moment ha hq hA hc
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hb.and hbar)
  have hm : Tendsto (fun n : ℕ => L + (n:ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have hp := hc.pos ((hm.eventually (eventually_gt_atTop 1)).mono
    fun _ ht => Real.rpow_pos_of_pos (log_pos ht) _)
  obtain ⟨n, hn, hn'⟩ := ((eventually_ge_atTop N).and hp).exists
  refine ⟨c, hc₀, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hn', Ioc_mem_nhdsGT hT] with h hh hh'
  obtain ⟨k,hk,hl,hu⟩ := grid_bracket ht hh.1 hh.2
  obtain ⟨hm₁, hm₂⟩ := hN k (hn.trans hk)
  exact hm₁ h (Y h) hl (hm₂ h hh' hu)

#print axioms double_grid_peaks
#print axioms double_grid_eventually

end Kirchhoff.Sharp
