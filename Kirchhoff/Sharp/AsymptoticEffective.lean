module

public import Kirchhoff.Sharp.AsymptoticCostPeak
public import Kirchhoff.Sharp.AsymptoticQuasi
public import Kirchhoff.Sharp.NecessaryEnvelope

@[expose] public section

/-!
# Sharp instantaneous clocks on the physical solution

For an increasing weight the adjusted clock is twice the tail integral
minus the value of the weight divided by the frequency. This correction
retains the sharp passage coefficient. The envelope version uses only
the sampled weight and applies without any monotonicity assumption.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter MeasureTheory Necessary
open scoped Topology

variable {T r x₀ N c A K : ℝ} {φ : ℝ → ℝ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

theorem spectral_cost_mono (hp : 0 < φ x₀) (hm : MonotoneOn φ (Ici x₀)) :
    Tendsto (fun x => x * φ x) atTop atTop ∧
      MonotoneOn (fun x => x * φ x) (Ici (max x₀ 0)) := by
  constructor
  · apply tendsto_atTop_mono' _ _ (tendsto_id.atTop_mul_const hp)
    filter_upwards [eventually_ge_atTop x₀,eventually_ge_atTop 0] with x h hx
    exact mul_le_mul_of_nonneg_left (hm le_rfl h h) hx
  · intro x hx y hy hxy
    obtain ⟨h,hx'⟩ := max_le_iff.mp hx
    exact mul_le_mul hxy (hm h (h.trans hxy) hxy)
      (hp.le.trans (hm le_rfl h h)) (hx'.trans hxy)

theorem costTail_spectral (φ : ℝ → ℝ) (hN : 0 < N) :
    costTail (fun x => x * φ x) N = 2 * continuousTail φ N - φ N / N := by
  have he : EqOn (fun v => v * φ v / v^3) (fun v => φ v / v^2) (Ioi N) := by
    intro v hv
    have hv' := hN.trans hv
    field_simp
  rw [costTail, continuousTail, setIntegral_congr_fun measurableSet_Ioi he,
    show N * φ N / N^2 = φ N / N by field_simp]

theorem spectral_cost_admissible (hp : 0 < φ x₀) (hm : MonotoneOn φ (Ici x₀)) :
    ∀ᶠ N in atTop, ∀ n, N ≤ freq n → N * φ N ≤ freq n * φ (freq n) := by
  have hm' := (spectral_cost_mono hp hm).2
  filter_upwards [eventually_ge_atTop (max x₀ 0)] with N hN n hn
  exact hm' hN (hN.trans hn) hn

theorem spectral_cost_estimates (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hw : Data φ r u₀ u₁) (hb : unbounded T u)
    (hp : 0 < φ x₀) (hm : MonotoneOn φ (Ici x₀)) :
    ∀ z > 0, z < 4*r → CostEstimate (fun x => x * φ x) z (doubledEnergy u 0) T u := by
  obtain ⟨hg,hm'⟩ := spectral_cost_mono hp hm
  exact fun _ hz hz' => continuous_cost hu hT hw hb hg hm' (spectral_cost_admissible hp hm) hz hz'

theorem effectiveTail_peaks_of_estimates {E : ℝ} (hv : (Flow.physical T u).Valid T)
    (hE₀ : 0 < E) (hest : ∀ z > 0, z < 4*r → CostEstimate (fun x => x * φ x) z E T u)
    (hp : 0 < φ x₀) (hm : MonotoneOn φ (Ici x₀))
    (hc : 0 < c) (hE : c * E < 4*r)
    (hA : 0 < A) (hA' : c * A^2 < 4*r) (L : ℝ) :
    ∃ᶠ h in 𝓝[>] (0:ℝ), let N := M u (T-h)/A
      h < T ∧ L < N ∧ IntegrableOn (fun v => φ v / v^2) (Ioi N) ∧
        0 < continuousTail φ N ∧ c * (2 * continuousTail φ N - φ N/N) < h := by
  obtain ⟨hg,hm'⟩ := spectral_cost_mono hp hm
  apply (costTail_peaks_of_estimates hv hg hm' hE₀ hest hc hE hA hA' (max L (max x₀ 0))).mono
  rintro h ⟨hh,hN,hi,_,hb'⟩
  obtain ⟨hL,hN'⟩ := max_lt_iff.mp hN
  obtain ⟨hx,hpos⟩ := max_lt_iff.mp hN'
  let N := M u (T-h)/A
  have hf : IntegrableOn (fun v => φ v / v^2) (Ioi N) := by
    refine hi.congr_fun (fun v hv => ?_) measurableSet_Ioi
    have hv' := hpos.trans hv
    field_simp
  rw [costTail_spectral φ hpos] at hb'
  exact ⟨hh,hL,hf,(continuousTail_restrict hp hm hpos hx.le le_rfl hf).2.1,hb'⟩

theorem effectiveTail_peaks (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hw : Data φ r u₀ u₁) (hb : unbounded T u)
    (hp : 0 < φ x₀) (hm : MonotoneOn φ (Ici x₀))
    (hc : 0 < c) (hE : c * doubledEnergy u 0 < 4*r)
    (hA : 0 < A) (hA' : c * A^2 < 4*r) (L : ℝ) :
    ∃ᶠ h in 𝓝[>] (0:ℝ), let N := M u (T-h)/A
      h < T ∧ L < N ∧ IntegrableOn (fun v => φ v / v^2) (Ioi N) ∧
        0 < continuousTail φ N ∧ c * (2 * continuousTail φ N - φ N/N) < h :=
  effectiveTail_peaks_of_estimates (valid hu hT) ((valid hu hT).E_pos hb)
    (spectral_cost_estimates hu hT hw hb hp hm) hp hm hc hE hA hA' L

/-- The envelope uses only the sampled weight. No monotonicity of
the original real or discrete weight is required. -/
theorem envelope_peaks (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hw : Data φ r u₀ u₁) (hb : unbounded T u) (hK : 0 ≤ K)
    (hc : 0 < c) (hE : c * doubledEnergy u 0 < 4*r)
    (hA : 0 < A) (hA' : c * A^2 < 4*r) (L : ℝ) :
    ∃ᶠ h in 𝓝[>] (0:ℝ), h < T ∧ L < M u (T-h)/A ∧
      IntegrableOn (fun v => costEnvelope φ K v / v^3) (Ioi (M u (T-h)/A)) ∧
      0 < costTail (costEnvelope φ K) (M u (T-h)/A) ∧
      c * costTail (costEnvelope φ K) (M u (T-h)/A) < h :=
  costTail_peaks (x₀ := 0) hu hT (hw.floor hu hT K) hb (costEnvelope_tendsto φ hK)
    ((costEnvelope_mono φ hK).monotoneOn _)
    (Eventually.of_forall fun _ _ hn => costEnvelope_le φ hK hn) hc hE hA hA' L

theorem continuousTail_scaled (hp : 0 < φ x₀) (hm : MonotoneOn φ (Ici x₀))
    (hA : 0 < A) (hN : 0 < N) (h : x₀ ≤ N) (h' : x₀ ≤ A*N)
    (hi : IntegrableOn (fun v => φ v / v^2) (Ioi N)) :
    min A 1 * continuousTail φ (A*N) ≤ 2 * continuousTail φ N - φ N/N := by
  have hl := continuousTail_lower hp hm hN h hi
  apply le_trans _ (show continuousTail φ N ≤ 2 * continuousTail φ N - φ N/N by
    linarith only [hl])
  rcases le_total 1 A with ha|ha
  · rw [min_eq_right ha, one_mul]
    exact (continuousTail_restrict hp hm hN h (le_mul_of_one_le_left hN.le ha) hi).2.2
  rw [min_eq_left ha]
  rcases eq_or_lt_of_le ha with ha'|ha'
  · rw [ha', one_mul, one_mul]
  have hxy := mul_lt_of_lt_one_left hN ha'
  have hi' := integrableOn_tail_extend hm (mul_pos hA hN) h' hxy.le hi
  have hu := (continuousTail_secant hm (mul_pos hA hN) h' hxy hi').2
  have h₁ := mul_le_mul_of_nonneg_left hu hA.le
  have h₂ : A * ((1/(A*N) - 1/N) * φ N) = (1-A)*(φ N/N) := by field_simp
  have h₃ := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ha)
  linarith only [h₁,h₂,h₃]

theorem effective_radius_bound_of_estimates {E : ℝ} (hv : (Flow.physical T u).Valid T)
    (hE : 0 < E) (hest : ∀ z > 0, z < 4*r → CostEstimate (fun x => x * φ x) z E T u)
    (hp : 0 < φ x₀) (hm : MonotoneOn φ (Ici x₀))
    {C : ℝ} (hC : 0 < C)
    (hclock : ∀ᶠ h in 𝓝[>] (0:ℝ), h ≤ C * continuousTail φ (M u (T-h))) :
    4*r ≤ C * max (E) √(E) := by
  let A := √E
  have hA : 0 < A := Real.sqrt_pos.mpr hE
  have he : A^2 = E := Real.sq_sqrt hE.le
  have hm₀ := lt_min hA one_pos
  have he' : E ≤ max E A * min A 1 := by
    rcases le_total 1 A with ha|ha
    · rw [min_eq_right ha, mul_one]
      exact le_max_left ..
    rw [min_eq_left ha]
    exact he.symm.le.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right (le_max_right ..) hA.le)
  by_contra! hlt
  have hc : 0 < C / min A 1 := div_pos hC hm₀
  have h₁ : C / min A 1 * E < 4*r := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hm₀]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left he' hC.le)
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right hlt hm₀
  have h₂ : C / min A 1 * A^2 < 4*r := by rwa [he]
  have hf := effectiveTail_peaks_of_estimates hv hE hest hp hm hc h₁ hA h₂ (max (max x₀ 0) (x₀/A))
  obtain ⟨h,⟨_,hL,hi,_,hs⟩,hh⟩ := (hf.and_eventually hclock).exists
  obtain ⟨hN,hN'⟩ := max_lt_iff.mp hL
  obtain ⟨hx,hpos⟩ := max_lt_iff.mp hN
  have hy := (div_lt_iff₀' hA).mp hN'
  have hl := mul_le_mul_of_nonneg_left (continuousTail_scaled hp hm hA hpos hx.le hy.le hi) hc.le
  rw [← mul_assoc, div_mul_cancel₀ C hm₀.ne', mul_div_cancel₀ _ hA.ne'] at hl
  exact hs.not_ge (hh.trans hl)

/-- A bound directly in terms of the unscaled physical mass. -/
theorem effective_radius_bound (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hw : Data φ r u₀ u₁) (hb : unbounded T u)
    (hp : 0 < φ x₀) (hm : MonotoneOn φ (Ici x₀))
    {C : ℝ} (hC : 0 < C)
    (hclock : ∀ᶠ h in 𝓝[>] (0:ℝ), h ≤ C * continuousTail φ (M u (T-h))) :
    4*r ≤ C * max (doubledEnergy u 0) √(doubledEnergy u 0) :=
  effective_radius_bound_of_estimates (valid hu hT) ((valid hu hT).E_pos hb)
    (spectral_cost_estimates hu hT hw hb hp hm) hp hm hC hclock

#print axioms costTail_spectral
#print axioms effectiveTail_peaks
#print axioms envelope_peaks
#print axioms continuousTail_scaled
#print axioms effective_radius_bound

end Kirchhoff.Sharp
