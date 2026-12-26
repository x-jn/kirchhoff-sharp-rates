module

public import Kirchhoff.Sharp.InverseDoubleSharp
public import Kirchhoff.Sharp.AsymptoticDefect
public import Kirchhoff.Sharp.NecessaryDefectRates

@[expose] public section

/-!
# Iterated-logarithmic bounds in terms of the missing energy

The strict inequalities make the endpoint case of zero defect meaningful
without division by zero. A fixed positive data radius then gives all
positive constants.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {q r c T : ℝ} {n : ℕ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}
  {P Q : ℕ → ℝ}

private theorem raise_energy {D R : ℝ} (hD : 0 ≤ D) (hc : 0 < c) (h : c*D < R) :
    ∃ E > D, 0 < E ∧ c*E < R := by
  obtain ⟨E,he,he'⟩ := exists_between ((lt_div_iff₀' hc).mpr h)
  exact ⟨E,he,hD.trans_lt he,(lt_div_iff₀' hc).mp he'⟩

theorem TracePair.iter_radius_peaks (ht : TracePair T u P Q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hw : Data (iterWeight q n) r u₀ u₁) (hb : unbounded T u)
    (hq : 1 < q) (hc : 0 < c) (hc' : c * energyDefect u P Q < 4*r * (2/(q-1))) (B : ℝ) :
    ∃ᶠ h in 𝓝[>] (0:ℝ), h < T ∧ B < M u (T-h) ∧
      c < h * (log^[n+1] (M u (T-h)))^(q-1) := by
  obtain ⟨E,hE,hpos,he⟩ := raise_energy ht.defect_nonneg hc hc'
  have hD := ht.budget hu hT hE
  obtain ⟨x₀,hx,hm⟩ := iterWeight_mono q n
  have hp := iterWeight_pos hx q n
  obtain ⟨hg,hm'⟩ := spectral_cost_mono hp hm
  exact iter_radius_peaks_of_estimates (valid hu hT) hpos
    (fun _ hz hz' => hD.continuous_cost hpos hu hT hw hb hg hm'
      (spectral_cost_admissible hp hm) hz hz') hq hc he B

theorem TracePair.iter_radius_integral (ht : TracePair T u P Q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hw : Data (iterWeight q n) r u₀ u₁) (hb : unbounded T u)
    (hq : 1 < q) (hc : 0 < c)
    (hc' : c * energyDefect u P Q < 4*r * (2/(q-1) * (iterSlope n)^(q-1))) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), c < h * (log^[n+1] (I T u h))^(q-1) := by
  obtain ⟨E,hE,hpos,he⟩ := raise_energy ht.defect_nonneg hc hc'
  have hD := ht.budget hu hT hE
  obtain ⟨x₀,hx,hm⟩ := iterWeight_mono q n
  have hp := iterWeight_pos hx q n
  obtain ⟨hg,hm'⟩ := spectral_cost_mono hp hm
  refine iter_radius_integral_of_clock hpos hg hm' ?_ hq hc he
  intro z hz hz'
  obtain ⟨h₁,h₂⟩ := hD.generalized_clock hpos hu hT hw hb hg hm'
    (spectral_cost_admissible hp hm) hz hz'
  exact ⟨h₁,0,le_rfl,by simpa only [add_zero] using h₂⟩

theorem TracePair.double_radius_lower (hpair : TracePair T u P Q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hw : Data (doubleWeight q) r u₀ u₁) (hb : unbounded T u)
    (hq : 1 < q) (hc : 0 < c) (hc' : c * energyDefect u P Q < 4*r * (2/(q-1))) :
    (∀ᶠ h in 𝓝[>] (0:ℝ), c < h * (log (log (I T u h)))^(q-1)) ∧
    ∀ B : ℝ, ∃ᶠ h in 𝓝[>] (0:ℝ), h < T ∧ B < M u (T-h) ∧
      c < h * (log (log (M u (T-h))))^(q-1) := by
  have hd := sub_pos.mpr hq
  have hD : 0 < 2/(q-1) := by positivity
  obtain ⟨s,hs,hs'⟩ := exists_between
    ((div_lt_iff₀' (by norm_num : (0:ℝ) < 4)).mpr ((div_lt_iff₀ hD).mpr hc'))
  have hs'' := (div_lt_iff₀ hD).mp ((div_lt_iff₀' (by norm_num : (0:ℝ) < 4)).mp hs)
  have ht := hw.double_to_iter hs'
  refine ⟨hpair.iter_radius_integral hu hT ht hb hq hc ?_, hpair.iter_radius_peaks hu hT ht hb hq hc hs''⟩
  simpa only [iterSlope, ite_eq_right one_ne_zero, Real.one_rpow, mul_one] using hs''

#print axioms TracePair.iter_radius_peaks
#print axioms TracePair.iter_radius_integral
#print axioms TracePair.double_radius_lower

end Kirchhoff.Sharp
