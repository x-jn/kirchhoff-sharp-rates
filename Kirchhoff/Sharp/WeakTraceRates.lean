module

public import Kirchhoff.Sharp.WeakTraceBarrier
public import Kirchhoff.Sharp.AsymptoticClock

@[expose] public section

/-!
# Pointwise lower rates under a terminal power-log bound

These hypotheses concern a positive defect and the regularity of the
terminal vector. The initial data can be arbitrary smooth data.
The same frequency cutoff, time interval and mass constant work for
every positive real moment.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary Escape
open scoped Topology

variable {T r c γ b : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ} {p q : ℕ → ℝ}

theorem weight_quotient_decreasing (hg : γ < 1) (b : ℝ) :
    ∃ R > 0, AntitoneOn (fun x => weight γ b x / x) (Ici R) := by
  obtain ⟨R,hR,hm⟩ := weight_mono (sub_pos.mpr hg) (-b)
  have hi (x : ℝ) (hx : 0 < x) :
      weight γ b x / x = (weight (1-γ) (-b) x)⁻¹ := by
    rw [weight, weight, Real.rpow_neg (log_shift_pos hx).le, Real.rpow_sub hx, Real.rpow_one]
    have hy := Real.rpow_pos_of_pos hx γ
    have hl := Real.rpow_pos_of_pos (log_shift_pos hx) b
    field_simp
  refine ⟨R,hR,?_⟩
  intro x hx y hy hxy
  have hx' := hR.trans_le (mem_Ici.mp hx)
  dsimp only
  rw [hi _ hx', hi _ (hx'.trans_le hxy)]
  simpa only [one_div] using one_div_le_one_div_of_le (weight_pos hx' _ _) (hm hx hy hxy)

theorem TracePair.pointwise_scale_at (h : TracePair T u p q) (hu : SmoothSolution u T u₀ u₁)
    (hT : 0 < T) {Ω : ℝ} (hΩ : StiffnessRate T u Ω)
    (hc : 0 < c) (hc' : c < escapedMass p q (doubledEnergy u 0)) (hγ : 0 < γ)
    (hγ' : γ < 1) (hr : 0 < r) (hw : TerminalData (weight γ b) r p q) :
    ∀ A > 0, Ω / (2*r) < A^(γ-1) * (1/(1-γ):ℝ)^b →
      ∀ᶠ d in 𝓝[>] (0:ℝ), √c * (A * rate γ b d) ≤ M u (T-d) ∧
        ∀ σ : ℝ, 0 < σ → c * (A * rate γ b d)^(4*σ) ≤ Z σ u (T-d) := by
  obtain ⟨R,_,hW⟩ := weight_quotient_decreasing hγ' b
  intro A hA hs
  have h₂ : 0 < 2*r := by positivity
  obtain ⟨ω,hω,hω'⟩ := exists_between ((div_lt_iff₀ h₂).mp hs)
  have hcut := h.lower_cutoff hu hT hc hc' hw hΩ hω
  have hlim₀ := (div_lt_iff₀ h₂).mpr hω'
  filter_upwards [hcut R, ((rate_tendsto hγ' b).const_mul_atTop hA).eventually
    (eventually_gt_atTop 0), (weight_ratio hγ hγ' b hA).eventually_const_lt hlim₀,
    self_mem_nhdsWithin] with d hd hN hlim hd'
  apply hd _ hN
  intro n hn hx
  have hd₀ : 0 < d := hd'
  have hbound := ((lt_div_iff₀ hd₀).mp hlim).le.trans (hW hn (hn.trans hx) hx)
  have hf := freq_pos n
  calc
    _ = 2*r * (ω / (2*r) * d) * freq n := by field_simp
    _ ≤ 2*r * (weight γ b (freq n) / freq n) * freq n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbound (by positivity)) hf.le
    _ = _ := by field_simp

theorem TracePair.pointwise_scale (h : TracePair T u p q) (hu : SmoothSolution u T u₀ u₁)
    (hT : 0 < T) (hc : 0 < c) (hc' : c < escapedMass p q (doubledEnergy u 0)) (hγ : 0 < γ)
    (hγ' : γ < 1) (hr : 0 < r) (hw : TerminalData (weight γ b) r p q) :
    ∀ A > 0, (terminalSlope p q (doubledEnergy u 0)) / (2*r) < A^(γ-1) * (1/(1-γ):ℝ)^b →
      ∀ᶠ d in 𝓝[>] (0:ℝ), √c * (A * rate γ b d) ≤ M u (T-d) ∧
        ∀ σ : ℝ, 0 < σ → c * (A * rate γ b d)^(4*σ) ≤ Z σ u (T-d) := by
  exact h.pointwise_scale_at hu hT (h.stiffness_rate hu hT) hc hc' hγ hγ' hr hw

theorem TracePair.pointwise_rates (h : TracePair T u p q) (hu : SmoothSolution u T u₀ u₁)
    (hT : 0 < T) (hg : phaseEnergy 1 p q < doubledEnergy u 0) (hγ : 0 < γ)
    (hγ' : γ < 1) (hr : 0 < r) (hw : TerminalData (weight γ b) r p q) :
    ∃ c > 0, ∃ A > 0, ∀ᶠ d in 𝓝[>] (0:ℝ), √c * (A * rate γ b d) ≤ M u (T-d) ∧
        ∀ σ : ℝ, 0 < σ → c * (A * rate γ b d)^(4*σ) ≤ Z σ u (T-d) := by
  obtain ⟨c,hc,hc'⟩ := exists_between (escapedMass_pos hg)
  have hcut := h.pointwise_scale hu hT hc hc' hγ hγ' hr hw
  have hp := one_div_pos.mpr (sub_pos.mpr hγ')
  have ht := (tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hγ')).const_mul_atTop
    (Real.rpow_pos_of_pos hp b)
  obtain ⟨A,hA,hs⟩ := ((eventually_mem_set.mpr (self_mem_nhdsWithin :
    Ioi (0:ℝ) ∈ 𝓝[>] (0:ℝ))).and
    (ht.eventually (eventually_gt_atTop ((terminalSlope p q (doubledEnergy u 0))/(2*r))))).exists
  exact ⟨c,hc,A,hA,hcut A hA (by rw [mul_comm (A ^ (γ-1))]; exact hs)⟩

end Kirchhoff.Sharp

#print axioms Kirchhoff.Sharp.TracePair.pointwise_scale
#print axioms Kirchhoff.Sharp.TracePair.pointwise_rates
