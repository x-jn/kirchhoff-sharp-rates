module

public import Kirchhoff.Sharp.NecessaryVirial
public import Kirchhoff.Sharp.NecessaryVirialWalls
public import Kirchhoff.Sharp.NecessaryOscillationConverse

@[expose] public section

/-!
# Repeated crossings of one trace-determined stiffness

Mean deviation on a short interval forces excursions of both signs
about the unique root of the terminal virial polynomial. An upper
bound for the normalized accumulated mass need hold only along a
sequence. There is no assumption on the terminal spectral radius.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary Virial
open scoped Topology

variable {T w L δ γ b r C : ℝ} {p q : ℕ → ℝ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

theorem TracePair.bilateral (h : TracePair T u p q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hL : L ∈ Icc (terminalStiffness p) (Flow.physical T u).C)
    (hr : Virial.residual (terminalStiffness p) (energyDefect u p q) L = 0)
    (hδ : 0 ≤ δ) (hw : 3*(Flow.physical T u).C*δ < √L*w) :
    let X := Flow.physical T u
    ∀ᶠ y in 𝓝[>] (0:ℝ),
      (∃ s ∈ Ioo (T-y) T, w*y < centerDeparture X L (T-y) s) →
      (∃ t ∈ Ico (T-y) T, X.c t < L-δ) ∧ (∃ t ∈ Ico (T-y) T, L+δ < X.c t) := by
  intro X
  let ε := 2*√L*w - 6*X.C*δ
  have hε : 0 < ε := by unfold ε X; linarith only [hw]
  filter_upwards [h.virial_uniform hu hT ε hε,Ioo_mem_nhdsGT hT] with y he hy hs
  obtain ⟨s,hs',hd⟩ := hs
  have hs₀ : s ∈ Icc (T-y) T := ⟨hs'.1.le,hs'.2.le⟩
  have hb : 6*X.C*δ + ε ≤ 2*√L*w := by unfold ε; linarith
  obtain ⟨⟨v,hv,hv'⟩,⟨r,hr',hr''⟩⟩ :=
    both_walls (valid hu hT) hy hs' (terminalStiffness_ge p) hL hr hδ hd (he s hs₀) hb
  exact ⟨⟨v,⟨hv.1,hv.2.trans_lt hs'.2⟩,hv'⟩,⟨r,⟨hr'.1,hr'.2.trans_lt hs'.2⟩,hr''⟩⟩

theorem TracePair.initial_crossings (h : TracePair T u p q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hb : unbounded T u) (hγ : 0 < γ) (hγ' : γ < 1) (hr : 0 < r)
    (hw : Data (weight γ b) r u₀ u₁)
    (hi : ∃ᶠ y in 𝓝[>] (0:ℝ), I T u y ≤ C * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) y) :
    let X := Flow.physical T u
    ∃ L ∈ Icc (terminalStiffness p) X.C,
      Virial.residual (terminalStiffness p) (energyDefect u p q) L = 0 ∧ ∃ δ > 0,
        ∀ᶠ y in 𝓝[>] (0:ℝ),
          I T u y ≤ C * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) y →
          (∃ t ∈ Ico (T-y) T, X.c t < L-δ) ∧ (∃ t ∈ Ico (T-y) T, L+δ < X.c t) := by
  intro X
  obtain ⟨K,hK,hmean,_⟩ := initial_oscillation hu hT hb hγ hγ' hr hw hi
  obtain ⟨L,hL,hr'⟩ := (h.virial_root hu hT).exists
  have hl := zero_lt_one.trans_le ((terminalStiffness_ge p).trans hL.1)
  have hC := hl.trans_le hL.2
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (show 0 < √L*(K/2)/(3*X.C) by positivity)
  have hc := h.bilateral hu hT hL hr' hδ.le
    ((lt_div_iff₀' (show 0 < 3*X.C by positivity)).mp hδ')
  refine ⟨L,hL,hr',δ,hδ,?_⟩
  filter_upwards [hc,hmean _ (half_lt_self hK)] with y hy hm hsmall
  obtain ⟨s,hs,hs'⟩ := hm hsmall
  exact hy ⟨s,hs,hs' L ⟨(terminalStiffness_ge p).trans hL.1,hL.2⟩⟩

#print axioms TracePair.bilateral
#print axioms TracePair.initial_crossings

end Kirchhoff.Sharp
