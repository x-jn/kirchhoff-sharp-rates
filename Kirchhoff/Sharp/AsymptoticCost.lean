module

public import Kirchhoff.Numerals
public import Kirchhoff.Sharp.NecessaryPositive
public import Kirchhoff.Sharp.NecessaryPhysical
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

/-!
# The clock associated with a monotone spectral cost

The boundary term in the passage estimate is part of the clock. Its
finite differences are trapped between the cost increment divided by
the two endpoint frequencies squared. In particular plateaus in the
cost produce exactly the same plateaus in this clock.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter MeasureTheory Necessary
open scoped Topology

variable {x₀ x y T r c z : ℝ} {G φ : ℝ → ℝ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

section
attribute [local instance] Kirchhoff.numeralTwo

/-- For G(x) = x φ(x), this is twice the continuous tail of φ minus φ(x)/x. -/
def costTail (G : ℝ → ℝ) (x : ℝ) :=
  2 * (∫ v in Ioi x, G v / v^3) - G x / x^2

end

private theorem cube_increment (hx : 0 < x) (hxy : x ≤ y) (D : ℝ) :
    IntegrableOn (fun v => D / v^3) (Ioc x y) ∧
      2 * (∫ v in Ioc x y, D / v^3) = D / x^2 - D / y^2 := by
  obtain ⟨hi,he⟩ := ClockIntegral.inverse_cube hx D
  obtain ⟨hi',he'⟩ := ClockIntegral.inverse_cube (hx.trans_le hxy) D
  have hi'' := hi.mono_set (show Ioc x y ⊆ Ioi x from Ioc_subset_Ioi_self)
  refine ⟨hi'', ?_⟩
  rw [← he, ← he', eq_sub_iff_add_eq, ← mul_add,
    ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi'' hi',
    Ioc_union_Ioi_eq_Ioi hxy]

theorem costTail_difference (hm : MonotoneOn G (Ici x₀))
    (hx : 0 < x) (h : x₀ ≤ x) (hxy : x ≤ y)
    (hi : IntegrableOn (fun v => G v / v^3) (Ioi x)) :
    (G y - G x) / y^2 ≤ costTail G x - costTail G y ∧
      costTail G x - costTail G y ≤ (G y - G x) / x^2 := by
  have hi' := hi.mono_set (show Ioc x y ⊆ Ioi x from Ioc_subset_Ioi_self)
  have he : (∫ v in Ioi x, G v / v^3) =
      (∫ v in Ioc x y, G v / v^3) + (∫ v in Ioi y, G v / v^3) := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi'
      (hi.mono_set (Ioi_subset_Ioi hxy)), Ioc_union_Ioi_eq_Ioi hxy]
  obtain ⟨hl,hl'⟩ := cube_increment hx hxy (G x)
  obtain ⟨hu,hu'⟩ := cube_increment hx hxy (G y)
  have h₁ := setIntegral_mono_on hl hi' measurableSet_Ioc fun v hv =>
    div_le_div_of_nonneg_right (hm h (h.trans hv.1.le) hv.1.le)
      (pow_pos (hx.trans hv.1) 3).le
  have h₂ := setIntegral_mono_on hi' hu measurableSet_Ioc fun v hv =>
    div_le_div_of_nonneg_right (hm (h.trans hv.1.le) (h.trans hxy) hv.2)
      (pow_pos (hx.trans hv.1) 3).le
  unfold costTail
  rw [he, sub_div, sub_div]
  exact ⟨by linarith only [hl',h₁], by linarith only [hu',h₂]⟩

theorem costTail_pos (hg : Tendsto G atTop atTop) (hm : MonotoneOn G (Ici x₀))
    (hx : 0 < x) (h : x₀ ≤ x) (hi : IntegrableOn (fun v => G v / v^3) (Ioi x)) :
    0 < costTail G x := by
  obtain ⟨y,hy,hg'⟩ := ((eventually_ge_atTop x).and
    (hg.eventually (eventually_gt_atTop (G x)))).exists
  have hy' := hx.trans_le hy
  obtain ⟨hi',he⟩ := ClockIntegral.inverse_cube hy' (G y)
  have hle := setIntegral_mono_on hi' (hi.mono_set (Ioi_subset_Ioi hy)) measurableSet_Ioi
    fun v hv => div_le_div_of_nonneg_right
      (hm (h.trans hy) ((h.trans hy).trans hv.le) hv.le) (pow_pos (hy'.trans hv) 3).le
  have hy₀ : 0 ≤ costTail G y := sub_nonneg.mpr
    (he.symm.le.trans (mul_le_mul_of_nonneg_left hle (by norm_num)))
  exact hy₀.trans_lt (sub_pos.mp ((div_pos (sub_pos.mpr hg') (by positivity)).trans_le
    (costTail_difference hm hx h hy hi).1))

theorem costTail_tendsto (hg : Tendsto G atTop atTop) (hm : MonotoneOn G (Ici x₀))
    (hi : ∀ᶠ x in atTop, IntegrableOn (fun v => G v / v^3) (Ioi x)) :
    Tendsto (costTail G) atTop (𝓝 0) := by
  have ht : Tendsto (fun x => 2 * (∫ v in Ioi x, G v / v^3)) atTop (𝓝 0) := by
    have hf : Tendsto (fun x => ∫ v in Ioi x, G v / v^3) atTop (𝓝 0) :=
      tendsto_integral_Ioi_zero tendsto_id
    simpa only [mul_zero] using hf.const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [hi,eventually_gt_atTop 0,eventually_ge_atTop x₀] with x hi' hx h
    exact (costTail_pos hg hm hx h hi').le
  · filter_upwards [hg.eventually (eventually_ge_atTop 0)] with x hx
    exact sub_le_self _ (div_nonneg hx (sq_nonneg _))

/-- The passage estimate at multiplier z and energy coefficient D. -/
def CostEstimate (G : ℝ → ℝ) (z D T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∃ a > 0, ∀ᶠ N in atTop, IntegrableOn (fun v => G v / v^3) (Ioi N) ∧
    ∀ h ∈ Ioo 0 a, I T u h ≤ z * G N →
      2*z * (∫ v in Ioi N, G v / v^3) ≤ D * h + I T u h/N^2

theorem costTail_barrier_of_estimate {D : ℝ} (hT : 0 < T)
    (hg : Tendsto G atTop atTop) (hm : MonotoneOn G (Ici x₀))
    (hE : 0 < D) (_hc : 0 < c) (hz : c * D < z) (hclock : CostEstimate G z D T u) :
    ∀ᶠ N in atTop, IntegrableOn (fun v => G v / v^3) (Ioi N) ∧
      0 < costTail G N ∧ c * costTail G N < T ∧
      ∀ h ∈ Ioc 0 (c * costTail G N), z * G N < I T u h := by
  obtain ⟨b,hb',hclock⟩ := hclock
  have ht := (costTail_tendsto hg hm (hclock.mono fun _ h => h.1)).const_mul c
  rw [mul_zero] at ht
  filter_upwards [hclock,eventually_gt_atTop 0,eventually_ge_atTop x₀,
    ht.eventually_lt_const hb',ht.eventually_lt_const hT] with N hh hN hn hsmall hsmall'
  have hp := costTail_pos hg hm hN hn hh.1
  refine ⟨hh.1,hp,hsmall',?_⟩
  intro h hτ
  by_contra! hle
  have h₁ := hh.2 h ⟨hτ.1,hτ.2.trans_lt hsmall⟩ hle
  have h₂ := div_le_div_of_nonneg_right hle (sq_nonneg N)
  have h₃ := mul_le_mul_of_nonneg_left hτ.2 hE.le
  have h₄ := mul_lt_mul_of_pos_right hz hp
  unfold costTail at h₃ h₄
  rw [mul_div_assoc] at h₂
  linarith only [h₁,h₂,h₃,h₄]

/-- The obstruction at the cost level G(N) is valid at all smaller
positive times. The multiplier z can approach four times the radius. -/
theorem costTail_barrier (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hw : Data φ r u₀ u₁) (hb : unbounded T u)
    (hg : Tendsto G atTop atTop) (hm : MonotoneOn G (Ici x₀))
    (hG : ∀ᶠ N in atTop, ∀ n, N ≤ freq n → G N ≤ freq n * φ (freq n))
    (hc : 0 < c) (hz : c * doubledEnergy u 0 < z) (hz' : z < 4*r) :
    ∀ᶠ N in atTop, IntegrableOn (fun v => G v / v^3) (Ioi N) ∧
      0 < costTail G N ∧ c * costTail G N < T ∧
      ∀ h ∈ Ioc 0 (c * costTail G N), z * G N < I T u h := by
  have hE : 0 < doubledEnergy u 0 := (valid hu hT).E_pos hb
  exact costTail_barrier_of_estimate hT hg hm hE hc hz
    (continuous_cost hu hT hw hb hg hm hG ((mul_pos hc hE).trans hz) hz')

#print axioms costTail_difference
#print axioms costTail_pos
#print axioms costTail_tendsto
#print axioms costTail_barrier

end Kirchhoff.Sharp
