module

public import Kirchhoff.Sharp.WeakTraceCenter
public import Kirchhoff.Sharp.WeakTraceCenteredModes

@[expose] public section

/-!
# A modal distortion estimate with a coefficient set by the defect

The limit is taken with one endpoint fixed. The comparison holds
simultaneously for every frequency once the first endpoint is
sufficiently close to the terminal time.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {T ω : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ} {p q : ℕ → ℝ}

/-- Every larger distortion coefficient is valid on a terminal interval,
at a constant reference stiffness allowed to depend on the coefficient. -/
def StiffnessRate (T : ℝ) (u : ℝ → ℝ → ℝ) (ω : ℝ) : Prop :=
  0 ≤ ω ∧ ∀ ν > ω, ∃ L ≥ 1,
    ∀ᶠ t in 𝓝[<] T, |(Flow.physical T u).c t - L| ≤ ν * √L

theorem TracePair.stiffness_rate (h : TracePair T u p q) (hu : SmoothSolution u T u₀ u₁)
    (hT : 0 < T) : StiffnessRate T u (terminalSlope p q (doubledEnergy u 0)) :=
  ⟨terminalSlope_nonneg h.bound, fun _ hν =>
    ⟨_,terminalCenter_ge h.bound,h.centered hu hT hν⟩⟩

theorem TracePair.compare_at_center (h : TracePair T u p q) (hu : SmoothSolution u T u₀ u₁)
    (hT : 0 < T) {L : ℝ} (hL : 1 ≤ L)
    (hω : ∀ᶠ t in 𝓝[<] T, |(Flow.physical T u).c t - L| ≤ ω * √L) :
    let X := Flow.physical T u
    ∀ᶠ t in 𝓝[<] T, ∀ n, X.e n t ≤ exp (ω * freq n * (T-t)) * (L * (p n^2 + q n^2)) ∧
      p n^2 + q n^2 ≤ exp (ω * freq n * (T-t)) * (L * X.e n t) := by
  intro X
  obtain ⟨b,hb,hc⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hω
  filter_upwards [Ico_mem_nhdsLT hT, Ioo_mem_nhdsLT hb] with t ht ht' n
  have hsub (s : ℝ) (hs : s ∈ Ico t T) : ∀ r ∈ Icc t s, |X.c r - L| ≤ ω * √L :=
    fun r hr => hc ⟨ht'.1.trans_le hr.1,hr.2.trans_lt hs.2⟩
  have he : Tendsto (X.e n) (𝓝[<] T) (𝓝 (p n^2 + q n^2)) := by
    rw [add_comm]
    unfold X Flow.e Flow.physical
    simpa only [mul_pow] using ((h.coord n).2.pow 2).add ((h.coord n).1.pow 2)
  have hi : Tendsto (fun s => s) (𝓝[<] T) (𝓝 T) := tendsto_id.mono_left nhdsWithin_le_nhds
  have htend := ((hi.sub_const t).const_mul (ω*freq n)).rexp
  constructor
  · refine ge_of_tendsto (htend.mul (he.const_mul L)) ?_
    filter_upwards [Ico_mem_nhdsLT ht.2] with s hs
    exact (centered_compare (valid hu hT) hL ht hs (hsub s hs) n).1
  · refine le_of_tendsto_of_tendsto he (htend.mul_const (L*X.e n t)) ?_
    filter_upwards [Ico_mem_nhdsLT ht.2] with s hs
    exact (centered_compare (valid hu hT) hL ht hs (hsub s hs) n).2

theorem TracePair.terminal_compare (h : TracePair T u p q) (hu : SmoothSolution u T u₀ u₁)
    (hT : 0 < T) (hω : terminalSlope p q (doubledEnergy u 0) < ω) :
    let L := terminalCenter p q (doubledEnergy u 0)
    let X := Flow.physical T u
    ∀ᶠ t in 𝓝[<] T, ∀ n, X.e n t ≤ exp (ω * freq n * (T-t)) * (L * (p n^2 + q n^2)) ∧
      p n^2 + q n^2 ≤ exp (ω * freq n * (T-t)) * (L * X.e n t) := by
  exact h.compare_at_center hu hT (terminalCenter_ge h.bound) (h.centered hu hT hω)

end Kirchhoff.Sharp

#print axioms Kirchhoff.Sharp.TracePair.terminal_compare
