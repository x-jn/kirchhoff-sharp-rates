module

public import Kirchhoff.Sharp.InverseIterDefect
public import Kirchhoff.Sharp.InverseDoubleWeight
public import Kirchhoff.Sharp.ThresholdRadius

@[expose] public section

/-!
# The critical radius in the iterated-logarithmic estimates

The data series need not converge at its abscissa. Strict inequalities
allow the use of an admitted radius just below it.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {q c T : ℝ} {n : ℕ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}
  {P Q : ℕ → ℝ}

private theorem use_smaller_radius {φ : ℝ → ℝ} {D X : ℝ}
    (hR : 0 < radius φ u₀ u₁) (hp : ∀ x > 0, 0 < φ x)
    (hD : 0 < D) (h : X < 4 * radius φ u₀ u₁ * D) :
    ∃ s, Data φ s u₀ u₁ ∧ X < 4*s*D := by
  obtain ⟨s,hs,hs'⟩ := exists_between
    ((div_lt_iff₀' (by norm_num : (0:ℝ) < 4)).mpr ((div_lt_iff₀ hD).mpr h))
  exact ⟨s,data_below_radius hR (Eventually.of_forall fun k =>
    (hp (freq k) (by unfold freq; positivity)).le) hs',
    (div_lt_iff₀ hD).mp ((div_lt_iff₀' (by norm_num : (0:ℝ) < 4)).mp hs)⟩

theorem TracePair.iter_critical (ht : TracePair T u P Q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hR : 0 < radius (iterWeight q n) u₀ u₁) (hb : unbounded T u) (hq : 1 < q) :
    let R := radius (iterWeight q n) u₀ u₁
    let D := energyDefect u P Q
    (∀ c > 0, c * D < 4*R * (2/(q-1) * (iterSlope n)^(q-1)) →
      ∀ᶠ h in 𝓝[>] (0:ℝ), c < h * (log^[n+1] (I T u h))^(q-1)) ∧
    (∀ c > 0, c * D < 4*R * (2/(q-1)) → ∀ B : ℝ,
      ∃ᶠ h in 𝓝[>] (0:ℝ), h < T ∧ B < M u (T-h) ∧
        c < h * (log^[n+1] (M u (T-h)))^(q-1)) := by
  have hp (x : ℝ) (hx : 0 < x) := iterWeight_pos hx q n
  have hd := sub_pos.mpr hq
  have hs := iterSlope_pos n
  constructor
  · intro c hc hc'
    obtain ⟨_,hw,he⟩ := use_smaller_radius hR hp (by positivity) hc'
    exact ht.iter_radius_integral hu hT hw hb hq hc he
  · intro c hc hc'
    obtain ⟨_,hw,he⟩ := use_smaller_radius hR hp (by positivity) hc'
    exact ht.iter_radius_peaks hu hT hw hb hq hc he

theorem TracePair.double_critical (ht : TracePair T u P Q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hR : 0 < radius (doubleWeight q) u₀ u₁) (hb : unbounded T u)
    (hq : 1 < q) (hc : 0 < c)
    (hc' : c * energyDefect u P Q < 4 * radius (doubleWeight q) u₀ u₁ * (2/(q-1))) :
    (∀ᶠ h in 𝓝[>] (0:ℝ), c < h * (log (log (I T u h)))^(q-1)) ∧
    ∀ B : ℝ, ∃ᶠ h in 𝓝[>] (0:ℝ), h < T ∧ B < M u (T-h) ∧
      c < h * (log (log (M u (T-h))))^(q-1) := by
  have hd := sub_pos.mpr hq
  obtain ⟨_,hw,he⟩ := use_smaller_radius hR (fun _ hx => doubleWeight_pos hx q) (by positivity) hc'
  exact ht.double_radius_lower hu hT hw hb hq hc he

#print axioms TracePair.iter_critical
#print axioms TracePair.double_critical

end Kirchhoff.Sharp
