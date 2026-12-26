module

public import Kirchhoff.Sharp.InverseDoubleSharp

@[expose] public section

/-!
# Infinite radii force larger normalized clocks

The quantifier over all positive radii refers to convergent series.
No real supremum is used to encode an unbounded set of radii.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {q T : ℝ} {n : ℕ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

private theorem radius_large {D : ℝ} (hD : 0 < D) (c E : ℝ) :
    ∃ r > 0, c * E < 4*r*D := by
  obtain ⟨r,hr⟩ := exists_gt (max 0 (c*E/D/4))
  obtain ⟨hr₁,hr₂⟩ := max_lt_iff.mp hr
  exact ⟨r,hr₁,(div_lt_iff₀ hD).mp ((div_lt_iff₀' (by norm_num : (0:ℝ) < 4)).mp hr₂)⟩

theorem iter_every_radius_growth (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hw : ∀ r > 0, Data (iterWeight q n) r u₀ u₁) (hb : unbounded T u) (hq : 1 < q) :
    Tendsto (fun h => h * (log^[n+1] (I T u h))^(q-1)) (𝓝[>] (0:ℝ)) atTop ∧
    ∀ c B : ℝ, ∃ᶠ h in 𝓝[>] (0:ℝ), h < T ∧ B < M u (T-h) ∧
      c < h * (log^[n+1] (M u (T-h)))^(q-1) := by
  have hd := sub_pos.mpr hq
  have hs := iterSlope_pos n
  constructor
  · apply tendsto_atTop.mpr
    intro c
    obtain ⟨r,hr,hr'⟩ := radius_large (D := 2/(q-1) * (iterSlope n)^(q-1))
      (by positivity) (max 1 c) (doubledEnergy u 0)
    have h := iter_radius_integral hu hT (hw r hr) hb hq (one_pos.trans_le (le_max_left ..)) hr'
    exact h.mono fun _ ht => (le_max_right _ _).trans ht.le
  · intro c B
    obtain ⟨r,hr,hr'⟩ := radius_large (D := 2/(q-1))
      (by positivity) (max 1 c) (doubledEnergy u 0)
    have h := iter_radius_peaks hu hT (hw r hr) hb hq (one_pos.trans_le (le_max_left ..)) hr' B
    exact h.mono fun _ ht => ⟨ht.1,ht.2.1,(le_max_right _ _).trans_lt ht.2.2⟩

theorem double_every_radius_growth (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hw : ∀ r > 0, Data (doubleWeight q) r u₀ u₁) (hb : unbounded T u) (hq : 1 < q) :
    Tendsto (fun h => h * (log (log (I T u h)))^(q-1)) (𝓝[>] (0:ℝ)) atTop ∧
    ∀ c B : ℝ, ∃ᶠ h in 𝓝[>] (0:ℝ), h < T ∧ B < M u (T-h) ∧
      c < h * (log (log (M u (T-h))))^(q-1) :=
  iter_every_radius_growth (n := 1) hu hT
    (fun s hs => (hw (s+1) (by positivity)).double_to_iter (lt_add_one s)) hb hq

#print axioms iter_every_radius_growth
#print axioms double_every_radius_growth

end Kirchhoff.Sharp
