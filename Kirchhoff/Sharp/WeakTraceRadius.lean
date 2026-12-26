module

public import Kirchhoff.Sharp.WeakTraceRates
public import Kirchhoff.Sharp.Threshold

@[expose] public section

/-!
# A bound on the terminal spectral radius along any bounded subsequence

A positive defect and a single sequence on which the normalized norm
is bounded already give a finite upper bound for every admitted radius
of the weak terminal state. No summability hypothesis on the initial
data enters this estimate.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary Escape
open scoped Topology

variable {T r B γ b : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ} {p q : ℕ → ℝ}

/-- The terminal radius bound as a function of the normalized size B of M,
the lower bound m on the escaped mass and the limiting modal slope ω. -/
def terminalBound (γ b B m ω : ℝ) : ℝ :=
  ω / (2 * ((B/√m)^(γ-1) * (1/(1-γ):ℝ)^b))

theorem TracePair.terminal_radius_le_at (h : TracePair T u p q) (hu : SmoothSolution u T u₀ u₁)
    (hT : 0 < T) {ω : ℝ} (hω : StiffnessRate T u ω)
    (hg : phaseEnergy 1 p q < doubledEnergy u 0) (hγ : 0 < γ)
    (hγ' : γ < 1) (hB : 0 < B)
    (hM : ∃ᶠ d in 𝓝[>] (0:ℝ), M u (T-d) ≤ B * rate γ b d)
    (hw : TerminalData (weight γ b) r p q) :
    r ≤ terminalBound γ b B (escapedMass p q (doubledEnergy u 0)) ω := by
  let m := escapedMass p q (doubledEnergy u 0)
  let L := (1/(1-γ):ℝ)^b
  have hm : 0 < m := escapedMass_pos hg
  have hm' := sqrt_pos.mpr hm
  have hL : 0 < L := rpow_pos_of_pos (one_div_pos.mpr (sub_pos.mpr hγ')) _
  have hD := div_pos hB hm'
  have hW := mul_pos (rpow_pos_of_pos hD (γ-1)) hL
  apply (le_div_iff₀ (mul_pos (by norm_num) hW)).mpr
  by_cases hr : 0 < r
  · suffices (B/√m)^(γ-1)*L ≤ ω/(2*r) by
      have hh := (le_div_iff₀ (by positivity : 0 < 2*r)).mp this
      change r * (2 * ((B/√m)^(γ-1)*L)) ≤ ω
      linarith only [hh]
    have ht : Tendsto (fun A : ℝ => A) (𝓝[>] (B/√m)) (𝓝 (B/√m)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto ((ht.rpow_const (p := γ-1) (Or.inl hD.ne')).mul_const L) ?_
    filter_upwards [self_mem_nhdsWithin] with A hA'
    have hl : B/√m < A := hA'
    have hA := hD.trans hl
    have hc : (B/A)^2 < m := by
      have h₁ : B/A < √m := (div_lt_iff₀ hA).mpr (by
        rw [mul_comm]
        exact (div_lt_iff₀ hm').mp hl)
      exact (pow_lt_pow_left₀ h₁ (div_pos hB hA).le (by decide : 2 ≠ 0)).trans_eq (sq_sqrt hm.le)
    obtain ⟨c,hc₀,hc₁⟩ := exists_between hc
    have hc₂ := (sq_nonneg _).trans_lt hc₀
    have hB' := (div_lt_iff₀ hA).mp ((lt_sqrt (div_pos hB hA).le).mpr hc₀)
    by_contra! hsmall
    have hk := h.pointwise_scale_at hu hT hω hc₂ hc₁ hγ hγ' hr hw A hA hsmall
    obtain ⟨d,hd,hd',hpos⟩ := (hM.and_eventually (hk.and ((rate_tendsto hγ' b).eventually
      (eventually_gt_atTop 0)))).exists
    have he := hd'.1.trans hd
    rw [← mul_assoc] at he
    exact (mul_lt_mul_of_pos_right hB' hpos).not_ge he
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hr)
      (mul_pos (by norm_num) hW).le).trans hω.1

theorem TracePair.terminal_radius_le (h : TracePair T u p q) (hu : SmoothSolution u T u₀ u₁)
    (hT : 0 < T) (hg : phaseEnergy 1 p q < doubledEnergy u 0) (hγ : 0 < γ)
    (hγ' : γ < 1) (hB : 0 < B)
    (hM : ∃ᶠ d in 𝓝[>] (0:ℝ), M u (T-d) ≤ B * rate γ b d)
    (hw : TerminalData (weight γ b) r p q) :
    r ≤ terminalBound γ b B (escapedMass p q (doubledEnergy u 0)) (terminalSlope p q (doubledEnergy u 0)) := by
  exact h.terminal_radius_le_at hu hT (h.stiffness_rate hu hT) hg hγ hγ' hB hM hw

/-- A positive radius at the trace makes the upper bound a bound on the
actual supremum. The critical radius need not be admitted. -/
theorem terminal_threshold_of_frequent {f g : ℝ → ℝ}
    (h : TracePair T u (fun n => freq n * coeff f n) (coeff g))
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hg : phaseEnergy 1 (fun n => freq n * coeff f n) (coeff g) < doubledEnergy u 0)
    (hγ : 0 < γ) (hγ' : γ < 1) (hB : 0 < B)
    (hM : ∃ᶠ d in 𝓝[>] (0:ℝ), M u (T-d) ≤ B * rate γ b d)
    (hr : 0 < r) (hw : Data (weight γ b) r f g) :
    let m := escapedMass (fun n => freq n * coeff f n) (coeff g) (doubledEnergy u 0)
    let U := terminalBound γ b B m (terminalSlope (fun n => freq n * coeff f n) (coeff g) (doubledEnergy u 0))
    IsLUB (radii (weight γ b) f g) (radius (weight γ b) f g) ∧
    r ≤ radius (weight γ b) f g ∧ radius (weight γ b) f g ≤ U ∧
    ∀ R > U, Threshold (weight γ b) r R f g := by
  intro m U
  have hupper : U ∈ upperBounds (radii (weight γ b) f g) :=
    fun _ hx => h.terminal_radius_le hu hT hg hγ hγ' hB hM (terminalData_iff.mpr hx.2)
  have hmem : r ∈ radii (weight γ b) f g := ⟨hr.le,hw⟩
  have hs : IsLUB (radii (weight γ b) f g) (radius (weight γ b) f g) :=
    isLUB_csSup ⟨r,hmem⟩ ⟨U,hupper⟩
  refine ⟨hs,hs.1 hmem,hs.2 hupper,fun R hR => Threshold.of_bounds hr hw ?_⟩
  intro t ht hd
  exact (hR.trans_le ht).not_ge (h.terminal_radius_le hu hT hg hγ hγ' hB hM
    (terminalData_iff.mpr hd))

end Kirchhoff.Sharp

#print axioms Kirchhoff.Sharp.TracePair.terminal_radius_le
#print axioms Kirchhoff.Sharp.terminal_threshold_of_frequent
