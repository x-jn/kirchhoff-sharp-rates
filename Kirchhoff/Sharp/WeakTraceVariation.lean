module

public import Kirchhoff.Sharp.WeakTraceCentered

@[expose] public section

/-!
# Stiffness excursions from a positive lower bound on the distortion

Every eventual interval containing the stiffness must have positive
width in the normalized scale. This conclusion also rules out a limit
of the stiffness at the terminal time.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {T L ω K : ℝ} {u : ℝ → ℝ → ℝ}

theorem StiffnessRate.of_window (hL : 1 ≤ L)
    (h : ∀ᶠ t in 𝓝[<] T, |(Flow.physical T u).c t - L| ≤ ω * √L) :
    StiffnessRate T u ω := by
  obtain ⟨t,ht⟩ := h.exists
  refine ⟨nonneg_of_mul_nonneg_left ((abs_nonneg _).trans ht)
    (sqrt_pos.mpr (zero_lt_one.trans_le hL)),fun ν hν => ⟨L,hL,?_⟩⟩
  exact h.mono fun _ ht => ht.trans (mul_le_mul_of_nonneg_right hν.le (sqrt_nonneg _))

theorem stiffness_oscillation (h₁ : ∀ᶠ t in 𝓝[<] T, 1 ≤ (Flow.physical T u).c t)
    (hK : 0 < K) (h : ∀ ω, StiffnessRate T u ω → K ≤ ω) :
    let c := (Flow.physical T u).c
    (∀ L ≥ 1, ∀ ω < K, ∃ᶠ t in 𝓝[<] T, ω*√L < |c t - L|) ∧
    (∀ a b : ℝ, 1 ≤ a → (∀ᶠ t in 𝓝[<] T, a ≤ c t ∧ c t ≤ b) →
      2*K*√((a+b)/2) ≤ b-a) ∧
    ∀ L : ℝ, ¬ Tendsto c (𝓝[<] T) (𝓝 L) := by
  intro c
  refine ⟨?_,?_,?_⟩
  · intro L hL ω hω
    by_contra hf
    exact hω.not_ge (h ω (.of_window hL ((not_frequently.mp hf).mono fun _ ht => le_of_not_gt ht)))
  · intro a b ha hab
    obtain ⟨_,hl,hr⟩ := hab.exists
    let L := (a+b)/2
    let w := (b-a)/(2*√L)
    have hL : 1 ≤ L := by unfold L; linarith only [ha,hl,hr]
    have hL₀ := zero_lt_one.trans_le hL
    have he : w*√L = (b-a)/2 := by unfold w; field_simp
    have hs : ∀ᶠ t in 𝓝[<] T, |c t - L| ≤ w*√L := by
      filter_upwards [hab] with t ht
      rw [he,abs_le]
      unfold L
      constructor <;> linarith only [ht.1,ht.2]
    have hw := h w (.of_window hL hs)
    have hmul := mul_le_mul_of_nonneg_right hw (sqrt_nonneg L)
    change 2*K*√L ≤ b-a
    linarith only [hmul,he]
  · intro L hl
    have hL : 1 ≤ L := ge_of_tendsto hl h₁
    have hL₀ := zero_lt_one.trans_le hL
    refine hK.not_ge (h 0 ⟨le_rfl,fun ν hν => ⟨L,hL,?_⟩⟩)
    filter_upwards [Metric.tendsto_nhds.mp hl (ν*√L) (by positivity)] with t ht
    rw [Real.dist_eq] at ht
    exact ht.le

end Kirchhoff.Sharp

#print axioms Kirchhoff.Sharp.stiffness_oscillation
