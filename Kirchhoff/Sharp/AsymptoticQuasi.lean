module

public import Kirchhoff.Sharp.AsymptoticTail
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

/-!
# Spectral integrability as an obstruction to unboundedness

We use only the interval on which the weight is positive and monotone.
The obstruction does not by itself assert a continuation theorem.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter MeasureTheory Necessary
open scoped Topology

variable {a x₀ x y T r : ℝ} {φ : ℝ → ℝ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

theorem integrableOn_tail_extend (hm : MonotoneOn φ (Ici x₀))
    (hx : 0 < x) (h : x₀ ≤ x) (hy : x ≤ y)
    (hi : IntegrableOn (fun z => φ z / z^2) (Ioi y)) :
    IntegrableOn (fun z => φ z / z^2) (Ioi x) := by
  have hφ : IntegrableOn φ (Icc x y) :=
    (hm.mono (show Icc x y ⊆ Ici x₀ from fun _ hz => h.trans hz.1)).integrableOn_isCompact
      isCompact_Icc
  have hK : ContinuousOn (fun z : ℝ => (z^2)⁻¹) (Icc x y) :=
    (continuousOn_id.pow 2).inv₀ (fun _ hz => (pow_pos (hx.trans_le hz.1) _).ne')
  rw [← Ioc_union_Ioi_eq_Ioi hy]
  exact ((hφ.mul_continuousOn hK isCompact_Icc).mono_set Ioc_subset_Icc_self).union hi

/-- The choice of the first large cutoff and the geometric ratio is immaterial. -/
theorem summable_grid_iff {b : ℝ} (ha : 1 < a) (hb : 1 < b)
    (hp : 0 < φ x₀) (hm : MonotoneOn φ (Ici x₀))
    (hx : 0 < x) (h : x₀ ≤ x) (hy : 0 < y) (h' : x₀ ≤ y) :
    Summable (fun k : ℕ => φ (a^k*x) / (a^k*x)) ↔
      Summable (fun k : ℕ => φ (b^k*y) / (b^k*y)) := by
  rw [← integrableOn_iff_summable_grid ha hp hm hx h,
    ← integrableOn_iff_summable_grid hb hp hm hy h']
  rcases le_total x y with hxy|hxy
  · exact ⟨fun hi => hi.mono_set (Ioi_subset_Ioi hxy), integrableOn_tail_extend hm hx h hxy⟩
  · exact ⟨integrableOn_tail_extend hm hy h' hxy, fun hi => hi.mono_set (Ioi_subset_Ioi hxy)⟩

theorem necessary_integrability (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hr : 0 < r) (hw : Data φ r u₀ u₁) (hb : unbounded T u)
    (hp : 0 < φ x₀) (hm : MonotoneOn φ (Ici x₀)) (hx : 0 < x) (h : x₀ ≤ x) :
    IntegrableOn (fun z => φ z / z^2) (Ioi x) ∧
      Tendsto (fun z => φ z / z) atTop (𝓝 0) := by
  have h₂ : (1:ℝ) < 2 := by norm_num
  obtain ⟨y, ⟨hs,_⟩, hy⟩ :=
    ((geometric_clock hu hT hr hw hb hp hm h₂).2.and (eventually_ge_atTop x)).exists
  have hi := integrableOn_tail_extend hm hx h hy
    ((integrableOn_iff_summable_grid h₂ hp hm (hx.trans_le hy) (h.trans hy)).mpr hs)
  have hlim : Tendsto (continuousTail φ) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  refine ⟨hi, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_⟩
  · filter_upwards [eventually_ge_atTop x] with z hz
    exact div_nonneg (hp.le.trans (hm le_rfl (h.trans hz) (h.trans hz))) (hx.le.trans hz)
  · filter_upwards [eventually_ge_atTop x] with z hz
    exact continuousTail_lower hp hm (hx.trans_le hz) (h.trans hz)
      (hi.mono_set (Ioi_subset_Ioi hz))

/-- Divergence of the quasianalytic integral prevents this blow-up
scenario for every solution whose initial weighted series converges. -/
theorem bounded_of_nonintegrable (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hr : 0 < r) (hw : Data φ r u₀ u₁)
    (hp : 0 < φ x₀) (hm : MonotoneOn φ (Ici x₀)) (hx : 0 < x) (h : x₀ ≤ x)
    (hd : ¬ IntegrableOn (fun z => φ z / z^2) (Ioi x)) :
    ∃ C : ℝ, ∀ t ∈ Ico 0 T, M u t ≤ C := by
  by_contra! hb
  exact hd (necessary_integrability hu hT hr hw hb hp hm hx h).1

theorem bounded_of_nonsummable (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hr : 0 < r) (hw : Data φ r u₀ u₁) (ha : 1 < a)
    (hp : 0 < φ x₀) (hm : MonotoneOn φ (Ici x₀)) (hx : 0 < x) (h : x₀ ≤ x)
    (hd : ¬ Summable (fun k : ℕ => φ (a^k*x) / (a^k*x))) :
    ∃ C : ℝ, ∀ t ∈ Ico 0 T, M u t ≤ C :=
  bounded_of_nonintegrable hu hT hr hw hp hm hx h
    (mt (integrableOn_iff_summable_grid ha hp hm hx h).mp hd)

#print axioms summable_grid_iff
#print axioms necessary_integrability
#print axioms bounded_of_nonintegrable
#print axioms bounded_of_nonsummable

end Kirchhoff.Sharp
