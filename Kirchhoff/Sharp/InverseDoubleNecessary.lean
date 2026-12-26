module

public import Kirchhoff.Sharp.AsymptoticFrequency
public import Kirchhoff.Sharp.InverseDoubleWeight
public import Kirchhoff.Sharp.InverseDoublePeak

@[expose] public section

/-!
# Universal lower bounds at the double-logarithmic scale

A finite singular time with positive radius at this weight forces q > 1.
The integrated lower bound holds throughout a terminal interval, and
the norm itself satisfies the matching lower bound frequently.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {a q κ r T : ℝ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

theorem double_grid_profile (ha : 1 < a) (hq : 1 < q) (hκ : 0 < κ) :
    Comparable atTop (fun n => κ * gridTail (doubleWeight q) a n)
      (fun n : ℕ => log (exp 1 + n) ^ (1-q)) := by
  obtain ⟨m, hm, M, hM, he⟩ := double_grid_bounds ha q
  obtain ⟨hw, c, hc, C, hC, ht⟩ := doubleWait_tail (one_lt_exp_iff.mpr zero_lt_one) hq
  have hg := (double_grid_summable ha).mpr hq
  refine ⟨κ*(m*c), by positivity, κ*(M*C), by positivity, Eventually.of_forall fun n => ?_⟩
  have hW := (summable_nat_add_iff n).mpr hw
  have hG := (summable_nat_add_iff n).mpr hg
  have hl := (hW.mul_left m).tsum_le_tsum (fun k => (he (k+n)).1) hG
  have hu := hG.tsum_le_tsum (fun k => (he (k+n)).2) (hW.mul_left M)
  rw [tsum_mul_left] at hl hu
  have hh := ht n
  simp_rw [Nat.add_comm n] at hh
  unfold gridTail
  simp only [mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hh.1 hm.le).trans hl) hκ.le,
    mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_left hh.2 hM.le)) hκ.le⟩

theorem integral_grid_barrier {φ : ℝ → ℝ} (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hr : 0 < r) (hw : Data φ r u₀ u₁) (hb : unbounded T u)
    {x₀ : ℝ} (hp : 0 < φ x₀) (hm : MonotoneOn φ (Ici x₀))
    (ha : 1 < a) (hκ' : κ < (1-1/a)*r/(doubledEnergy u 0+1)) :
    ∀ᶠ n : ℕ in atTop, ∀ h ∈ Ioc 0 T, h < κ * gridTail φ a n →
      (r/(2*a) * φ x₀) * a^n ≤ I T u h := by
  have ha' := one_pos.trans ha
  have hx' := tendsto_pow_atTop_atTop_of_one_lt ha
  have hgrid := hx'.eventually (geometric_clock hu hT hr hw hb hp hm ha).2
  simp only [← pow_add] at hgrid
  filter_upwards [hgrid, hx'.eventually (eventually_ge_atTop x₀)] with n hn hn' h hh hlt
  have hs : Summable (fun k : ℕ => φ (a^k) / a^k) := (summable_nat_add_iff n).mp hn.1
  have hpos := gridTail_pos hs ha hp hm hn'
  have hB : r/(2*a) * a^n * φ (a^n) ≤ I T u h := by
    by_contra! hI
    exact (hlt.trans (mul_lt_mul_of_pos_right hκ' hpos)).not_ge (hn.2 h hh hI.le)
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_left (hm le_rfl hn' hn') (by positivity : 0 ≤ r/(2*a) * a^n)).trans hB

/-- These necessary bounds use only the physical equation, the initial
radius, and unboundedness on the given finite interval. -/
theorem double_necessary (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hr : 0 < r) (hw : Data (doubleWeight q) r u₀ u₁) (hb : unbounded T u) :
    1 < q ∧
    (∃ c > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), 1 < I T u h ∧
      c * h ^ (-1 / (q-1)) ≤ log (log (I T u h))) ∧
    (∃ c > 0, ∃ᶠ h in 𝓝[>] (0:ℝ), h < T ∧ 1 < M u (T-h) ∧
      c * h ^ (-1 / (q-1)) ≤ log (log (M u (T-h)))) := by
  have hE : 0 < doubledEnergy u 0 := (valid hu hT).E_pos hb
  obtain ⟨x₀, hx, hm⟩ := doubleWeight_mono q
  have hp := doubleWeight_pos hx q
  let a : ℝ := 2
  have ha : 1 < a := by norm_num [a]
  have ha' := one_pos.trans ha
  have hκ₀ : 0 < (1-1/a)*r/(doubledEnergy u 0+1) := by
    have : 0 < 1-1/a := by norm_num [a]
    positivity
  obtain ⟨κ, hκ, hκ'⟩ := exists_between hκ₀
  have hd := sub_pos.mpr ha
  obtain ⟨A, hA, hA'⟩ := exists_between
    (Real.sqrt_pos_of_pos (by positivity : 0 < r/(2*a)*(a-1)/κ))
  have he := (lt_div_iff₀' hκ).mp ((Real.lt_sqrt hA.le).mp hA')
  obtain ⟨hs, hpeak⟩ := geometric_peaks hu hT hr hw hb hp hm ha hκ hκ' hA he
  have hq := (double_grid_summable ha).mp hs
  have hc := double_grid_profile ha hq hκ
  have ht := (gridTail_tendsto (doubleWeight q) a).const_mul κ
  rw [mul_zero] at ht
  refine ⟨hq, double_grid_eventually ha hq (by positivity : 0 < r/(2*a) * doubleWeight q x₀)
      hT hc ht (integral_grid_barrier hu hT hr hw hb hp hm ha hκ'),
    double_grid_peaks (Y := fun h => M u (T-h)) ha hq hA hc ht hpeak⟩

#print axioms double_necessary

end Kirchhoff.Sharp
