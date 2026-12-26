module

public import Kirchhoff.Sharp.PeriodicNaturalProxy
public import Kirchhoff.Sharp.Threshold

@[expose] public section

/-!
# Intrinsic test without monotonicity or continuity

Only the values above frequency one enter the test. Extending the weight
constantly below one changes no term of the physical spectral series.
The monotone envelope is used to find a schedule, and all radius tests
are made with the original weight at the actual frequencies.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Gevrey Filter MeasureTheory Set

variable {φ : ℝ → ℝ} {a : ℝ} {L : Shift}

/-- Constant extension only outside the physical range. -/
def physicalWeight (φ : ℝ → ℝ) (x : ℝ) := φ (max 1 x)

theorem physicalWeight_freq (φ : ℝ → ℝ) (n : ℕ) :
    physicalWeight φ (freq n) = φ (freq n) := by
  have hn : 1 ≤ freq n := le_add_of_nonneg_left (Nat.cast_nonneg n)
  exact congrArg φ (max_eq_right hn)

theorem physicalWeight_threshold {r R : ℝ} {f g : ℝ → ℝ} :
    Threshold (physicalWeight φ) r R f g ↔ Threshold φ r R f g :=
  threshold_iff_of_eventuallyEq (Eventually.of_forall (physicalWeight_freq φ))

/-- No regularity assumption on the weight is needed for this series. -/
theorem NaturalWeight.physical_summable (h : NaturalWeight φ)
    (hp : 0 < φ 1) (ha : 1 < a) :
    Summable (fun j : ℕ => φ (a^j) / a^j) := by
  obtain ⟨C,hC,hu⟩ := h.durations
  apply h.tail.summable ha (fun _ hx => h.positive hp hx) (mul_pos hC hp)
  intro x hx
  simpa only [div_one] using (div_le_iff₀ (zero_lt_one.trans_le hx)).mp (hu 1 le_rfl x hx)

/-- For measurable weights the continuous integral also converges. -/
theorem NaturalWeight.physical_integrable (h : NaturalWeight φ)
    (hp : 0 < φ 1) (hm : AEMeasurable φ (volume.restrict (Ioi 1))) :
    IntegrableOn (fun x => φ x / x^2) (Ioi 1) := by
  obtain ⟨ψ,hψ,hp',⟨_,_,hcmp⟩,hn⟩ := h.majorant hp
  have hi : Integrable (fun x => ψ x / x^2) (volume.restrict (Ioi 1)) :=
    hn.integrable (fun _ _ => hp' _) (hψ.monotoneOn _)
  apply hi.mono' (hm.div (measurable_id.pow_const 2).aemeasurable).aestronglyMeasurable
  apply ae_restrict_of_forall_mem measurableSet_Ioi
  intro y hy
  change ‖φ y / y^2‖ ≤ ψ y / y^2
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (h.positive hp hy.le).le (sq_nonneg y))]
  apply div_le_div_of_nonneg_right _ (sq_nonneg y)
  simpa only [max_eq_right hy.le] using (hcmp y).1

theorem NaturalWeight.physical (h : NaturalWeight φ) (hp : 0 < φ 1) (ha : 1 < a) :
    ∃ L : Shift, L.Square a ∧ Window a L (physicalWeight φ) := by
  obtain ⟨ψ,hm,hp',⟨D,hD,hcmp⟩,hψ⟩ := h.majorant hp
  obtain ⟨S,hS,hw⟩ := hψ.schedule (fun x _ => hp' x) (hm.monotoneOn _) ha
  refine ⟨S,hS,?_⟩
  intro V hV U hU
  obtain ⟨c,hc,C,hC,hb⟩ := hw V hV U hU
  refine ⟨c/D,by positivity,C,hC,?_⟩
  intro j x hx hy
  obtain ⟨h₁,h₂⟩ := hb j x hx hy
  refine ⟨?_,(hcmp x).1.trans h₂⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ hD, mul_comm (physicalWeight _ _)]
  exact h₁.trans (hcmp x).2

private theorem natural_of_extension (h : NaturalWeight (physicalWeight φ)) :
    NaturalWeight φ := by
  obtain ⟨b,hb,hl⟩ := h.growth
  obtain ⟨C,hC,hu⟩ := h.durations
  refine ⟨⟨b,hb,?_⟩, ⟨C,hC,?_⟩, ?_⟩
  · intro x hx
    have hb' := one_le_mul_of_one_le_of_one_le hb.le hx
    simpa only [physicalWeight,max_eq_right hx,max_eq_right hb'] using hl x hx
  · intro x hx y hy
    simpa only [physicalWeight,max_eq_right hx,max_eq_right (hx.trans hy)] using hu x hx y hy
  · intro ε hε
    obtain ⟨B,hB,hcut⟩ := h.tail ε hε
    refine ⟨B,hB,?_⟩
    intro x hx y hy
    simpa only [physicalWeight,max_eq_right hx,max_eq_right hy] using hcut x hx y hy

/-- One chosen scale, the full scalar characterization, and all possible
scales are equivalent. The criterion below does not involve the wave. -/
theorem physicalWeight_iff :
    (0 < φ 1 ∧ NaturalWeight φ) ↔
      ∃ a : ℝ, 1 < a ∧ ∃ L : Shift, L.Square a ∧ Window a L (physicalWeight φ) := by
  constructor
  · rintro ⟨hp,h⟩
    exact ⟨2,one_lt_two,h.physical hp one_lt_two⟩
  · rintro ⟨a,ha,S,hS,hw⟩
    refine ⟨?_,natural_of_extension (hw.natural ha hS)⟩
    obtain ⟨c,hc,C,_,hb⟩ := hw 1 one_pos 1 one_pos
    have hh := (hb 0 1 (by simp) (by simp)).1
    exact hc.trans_le (by simpa [S.initial,physicalWeight] using hh)

theorem physicalWeight_all_iff :
    (0 < φ 1 ∧ NaturalWeight φ) ↔
      ∀ a : ℝ, 1 < a → ∃ L : Shift, L.Square a ∧ Window a L (physicalWeight φ) :=
  ⟨fun h _ ha => h.2.physical h.1 ha,
   fun h => physicalWeight_iff.mpr ⟨2,one_lt_two,h 2 one_lt_two⟩⟩

#print axioms NaturalWeight.physical_summable
#print axioms NaturalWeight.physical_integrable
#print axioms physicalWeight_threshold
#print axioms physicalWeight_iff
#print axioms physicalWeight_all_iff

end Kirchhoff.Sharp
