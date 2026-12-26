module

public import Kirchhoff.Numerals
public import Kirchhoff.Sharp.DilationTail
public import Kirchhoff.Sharp.DilationRates

@[expose] public section

/-!
# Constructed and universal rates in the exact tail variable

For the class with a strict upper dilation bound, fixed multiplicative
constants in the tail clock give only fixed factors after inversion.
-/

noncomputable section
namespace Kirchhoff.Sharp.Dilation

open Set Filter Necessary
open scoped Topology

variable {φ : ℝ → ℝ} {b D X T r : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

section
attribute [local instance] Kirchhoff.numeralFour

def ExactRates (φ : ℝ → ℝ) (X T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ σ : ℝ, 0 < σ → Comparable (𝓝[<] T) (Z σ u)
    (fun t => tailInverse φ X (T-t) ^ (4*σ))) ∧
  Comparable (𝓝[<] T) (M u) (fun t => tailInverse φ X (T-t)) ∧
  Comparable (𝓝[>] (0:ℝ)) (I T u) (fun h => h * tailInverse φ X h ^ 2)

end

theorem Rates.exact_rates (h : Rates φ T u) (H : Upper φ b D X) :
    ExactRates φ X T u := by
  have ht : Tendsto (fun t => T-t) (𝓝[<] T) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hi : Tendsto (fun t : ℝ => t) (𝓝[<] T) (𝓝 T) :=
        tendsto_id'.mpr nhdsWithin_le_nhds
      simpa only [sub_self] using hi.const_sub T
    · filter_upwards [self_mem_nhdsWithin] with t ht using sub_pos.mpr ht
  have hc := H.tail_comparison.symm
  have hct := hc.comp ht
  have hp := H.tail_diverges.eventually (eventually_gt_atTop 0)
  refine ⟨fun σ hσ => (h.1 σ hσ).trans (hct.rpow (ht.eventually hp) _),
    h.2.1.trans hct,h.2.2.trans ?_⟩
  have hs : Comparable (𝓝[>] (0:ℝ)) (fun h => inverse φ h ^ 2)
      (fun h => tailInverse φ X h ^ 2) := by
    simpa only [Real.rpow_two] using hc.rpow hp 2
  have hh : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 ≤ h := by
    filter_upwards [self_mem_nhdsWithin] with h hh using le_of_lt hh
  exact (Comparable.refl (fun h => h)).mul hs hh (Eventually.of_forall fun _ => sq_nonneg _)

/-- The eventual integral and frequent pointwise inequalities use the
same inverse as the constructed wave, at every admitted positive radius. -/
theorem Upper.necessary_exact (H : Upper φ b D X) (hu : SmoothSolution u T u₀ u₁)
    (hT : 0 < T) (hr : 0 < r) (hw : Data φ r u₀ u₁) (hb : unbounded T u) :
    (∃ c > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), c * (h * tailInverse φ X h ^ 2) < I T u h) ∧
    (∃ c > 0, ∃ᶠ h in 𝓝[>] (0:ℝ), h < T ∧ c * tailInverse φ X h < M u (T-h)) := by
  obtain ⟨_,_,C,hC,hcomp⟩ := H.tail_comparison
  constructor
  · obtain ⟨c,hc,hi⟩ := H.necessary_integral hu hT hr hw hb
    refine ⟨c/C^2,by positivity,?_⟩
    filter_upwards [hi,hcomp,H.tail_diverges.eventually (eventually_ge_atTop 0),
      self_mem_nhdsWithin] with h hh hq hp h₀
    have h₀' : 0 ≤ h := le_of_lt h₀
    apply lt_of_le_of_lt _ hh
    calc
      _ ≤ c/C^2 * (h * (C * inverse φ h)^2) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hq.2 _) h₀') (by positivity)
      _ = _ := by field_simp
  · obtain ⟨c,hc,hp⟩ := H.necessary_peaks hu hT hr hw hb
    refine ⟨c/C,by positivity,(hp.and_eventually hcomp).mono ?_⟩
    rintro h ⟨⟨ht,hm⟩,_,h₁⟩
    refine ⟨ht,lt_of_le_of_lt ?_ hm⟩
    apply (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ c/C)).trans_eq
    field_simp

#print axioms Rates.exact_rates
#print axioms Upper.necessary_exact

end Kirchhoff.Sharp.Dilation
