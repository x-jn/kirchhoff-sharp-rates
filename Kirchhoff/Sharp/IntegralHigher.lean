module

public import Kirchhoff.Sharp.IntegralCapMoment
public import Kirchhoff.Sharp.NecessaryRates
public import Kirchhoff.Sharp.Clock

@[expose] public section

/-!
# Necessary growth of higher energies on the physical string

The unboundedness hypothesis refers only to M. A separate power-domain
calculation identifies each higher energy with a convergent series.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {T γ b r σ R : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

theorem ratePow_eq_pow (γ b α : ℝ) {h : ℝ} (hh : 0 < h) (hh' : h < 1) :
    ratePow γ b α h = rate γ b h ^ α := by
  have hL := Real.log_pos ((one_lt_div hh).mpr hh')
  rw [ratePow, rate, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hh.le, ← Real.rpow_mul hL.le]
  ring_nf

/-- Positive radius controls the genuine spectral norms at every fixed
smooth time and every real power. -/
theorem Data.all_moments (hw : Data (weight γ b) r u₀ u₁)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (hγ : 0 < γ) (hr : 0 < r) :
    ∀ t ∈ Ico 0 T, ∀ s : ℝ, InDomain (1/2+s) (u t) ∧ InDomain s (velocity u t) ∧
      HasSum (fun n => freq n ^ (4*s) * (Flow.physical T u).e n t) (Z s u t) :=
  fun _ ht s => physical_moment hu ht s
    ((hw.modal hu).moment (valid hu hT) hγ hr ht (4*s))

private theorem moment_main (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hγ : 0 < γ) (hγ' : γ < 1) (hr : 0 < r) (hw : Data (weight γ b) r u₀ u₁)
    (hb : unbounded T u) (hσ : 0 < σ)
    (hc : (1-γ < 4*σ ∨ (1-γ = 4*σ ∧ -1 ≤ b)) ∨
      ∃ R > 0, ∃ᶠ h in 𝓝[>] (0:ℝ),
        I T u h < R * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) h) :
    ∃ C > 0, ∃ᶠ h in 𝓝[>] (0:ℝ), C * ratePow γ b (4*σ) h < Z σ u (T-h) := by
  let X := Flow.physical T u
  have hv : X.Valid T := valid hu hT
  have hm : ModalData X (weight γ b) r := hw.modal hu
  have htail := hm.half (fourth_moment hu hv.zero)
  have hE := hv.E_pos hb
  have hB := radiusThreshold_pos (b := b) hE hγ hγ' hr
  have hi := necessary_integral hv hγ hγ' hr hm hb _ (half_lt_self hB)
  have hs : ∀ t ∈ Ico 0 T, HasSum (fun n => freq n ^ (4*σ) * X.e n t) (Z σ u t) :=
    fun t ht => (hw.all_moments hu hT hγ hr t ht σ).2.2
  have he : ∃ C > 0, ∃ᶠ h in 𝓝[>] (0:ℝ), C * rate γ b h ^ (4*σ) < Z σ u (T-h) := by
    rcases hc with hc | ⟨R,hR,hR'⟩
    · exact moment_frequent_of_integral hv hE hγ hγ' hr htail (half_pos hB) hi hc hs
    · exact moment_frequent_of_cap hv hE hγ hγ' hr htail (half_pos hB) hR hi hR'
        (by positivity : 0 ≤ 4*σ) hs
  obtain ⟨C,hC,hf⟩ := he
  refine ⟨C,hC,(hf.and_eventually
    (eventually_mem_set.mpr (Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)))).mono ?_⟩
  rintro h ⟨hh, ht⟩
  rwa [ratePow_eq_pow _ _ _ ht.1 ht.2]

/-- Universal frequent bound above the fractional threshold, including
the boundary for every logarithmic exponent at least −1. -/
theorem necessary_moment (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hγ : 0 < γ) (hγ' : γ < 1) (hr : 0 < r) (hw : Data (weight γ b) r u₀ u₁)
    (hb : unbounded T u) (hσ : 1-γ < 4*σ ∨ (1-γ = 4*σ ∧ -1 ≤ b)) :
    ∃ C > 0, ∃ᶠ h in 𝓝[>] (0:ℝ), C * ratePow γ b (4*σ) h < Z σ u (T-h) := by
  have hp : 0 < σ := by rcases hσ with h | h <;> linarith
  exact moment_main hu hT hγ hγ' hr hw hb hp (Or.inl hσ)

/-- A finite lower limit of the normalized integral suffices for every
positive fractional order. No upper bound on a whole interval is needed. -/
theorem necessary_moment_of_finite_liminf (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hγ : 0 < γ) (hγ' : γ < 1) (hr : 0 < r) (hw : Data (weight γ b) r u₀ u₁)
    (hb : unbounded T u) (hR : 0 < R)
    (hi : ∃ᶠ h in 𝓝[>] (0:ℝ), I T u h < R * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) h)
    (hσ : 0 < σ) :
    ∃ C > 0, ∃ᶠ h in 𝓝[>] (0:ℝ), C * ratePow γ b (4*σ) h < Z σ u (T-h) :=
  moment_main hu hT hγ hγ' hr hw hb hσ (Or.inr ⟨R,hR,hi⟩)

#print axioms Data.all_moments
#print axioms necessary_moment
#print axioms necessary_moment_of_finite_liminf

end Kirchhoff.Sharp
