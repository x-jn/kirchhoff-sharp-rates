module

public import Kirchhoff.Sharp.WeakTraceBarrier

@[expose] public section

/-!
# Consequences of a positive energy defect alone

Every fixed multiple of the reciprocal remaining time is ultimately
below the escaping frequencies. In particular, the corresponding
normalized moments diverge to infinity, with no regularity assumption
on the terminal vector or the initial spectrum. A positive analytic
radius at the terminal vector rules out a defect.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary Escape
open scoped Topology

variable {T c r : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ} {p q : ℕ → ℝ}

/-- The lower bound works simultaneously for all positive moments. -/
theorem TracePair.reciprocal_cutoff (h : TracePair T u p q) (hu : SmoothSolution u T u₀ u₁)
    (hT : 0 < T) (hc : 0 < c) (hc' : c < escapedMass p q (doubledEnergy u 0))
    (A : ℝ) (hA : 0 < A) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), √c * A ≤ d * M u (T-d) ∧
      ∀ σ : ℝ, 0 < σ → c * A^(4*σ) ≤ d^(4*σ) * Z σ u (T-d) := by
  let K := terminalSlope p q (doubledEnergy u 0) + 1
  have hk : terminalSlope p q (doubledEnergy u 0) < K := lt_add_of_pos_right _ one_pos
  have hK : 0 ≤ K := (terminalSlope_nonneg h.bound).trans hk.le
  have hw : TerminalData (fun _ => K*A/2) 1 p q :=
    (h.psum.add h.qsum).mul_left (exp (2*1*(K*A/2)))
  filter_upwards [h.lower_cutoff hu hT hc hc' hw (h.stiffness_rate hu hT) hk 0,self_mem_nhdsWithin] with d hcut hd
  have hd' : 0 < d := hd
  have hbound (n : ℕ) (_ : 0 ≤ freq n) (hn : freq n ≤ A/d) : K * freq n * d ≤ 2*1*(K*A/2) := by
    rw [mul_assoc]
    have hk := mul_le_mul_of_nonneg_left ((le_div_iff₀ hd').mp hn) hK
    linarith only [hk]
  obtain ⟨hM,hZ⟩ := hcut (A/d) (div_pos hA hd') hbound
  constructor
  · rw [← mul_div_assoc] at hM
    exact (div_le_iff₀' hd').mp hM
  intro σ hσ
  have hs := hZ σ hσ
  rw [Real.div_rpow hA.le hd'.le, ← mul_div_assoc] at hs
  exact (div_le_iff₀' (rpow_pos_of_pos hd' _)).mp hs

theorem TracePair.superlinear (h : TracePair T u p q) (hu : SmoothSolution u T u₀ u₁)
    (hT : 0 < T) (hg : phaseEnergy 1 p q < doubledEnergy u 0) :
    Tendsto (fun d => d * M u (T-d)) (𝓝[>] (0:ℝ)) atTop ∧
    ∀ σ : ℝ, 0 < σ → Tendsto (fun d => d^(4*σ) * Z σ u (T-d)) (𝓝[>] (0:ℝ)) atTop := by
  obtain ⟨c,hc,hc'⟩ := exists_between (escapedMass_pos hg)
  have hk := h.reciprocal_cutoff hu hT hc hc'
  constructor
  · refine tendsto_atTop.mpr fun B => ?_
    obtain ⟨A,hA⟩ := exists_gt (max 0 (B / √c))
    have hB := (div_lt_iff₀' (sqrt_pos.mpr hc)).mp ((le_max_right ..).trans_lt hA)
    exact (hk A ((le_max_left ..).trans_lt hA)).mono fun _ hd => hB.le.trans hd.1
  intro σ hσ
  refine tendsto_atTop.mpr fun B => ?_
  have ht := (tendsto_rpow_atTop (show 0 < 4*σ by positivity)).const_mul_atTop hc
  obtain ⟨A,hA,hB⟩ := ((eventually_gt_atTop (0:ℝ)).and (ht.eventually (eventually_ge_atTop B))).exists
  exact (hk A hA).mono fun _ hd => hB.trans (hd.2 σ hσ)

theorem TracePair.no_analytic (h : TracePair T u p q) (hu : SmoothSolution u T u₀ u₁)
    (hT : 0 < T) (hg : phaseEnergy 1 p q < doubledEnergy u 0) (hr : 0 < r) :
    ¬ TerminalData id r p q := by
  intro hw
  obtain ⟨c,hc,hc'⟩ := exists_between (escapedMass_pos hg)
  have ht : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  let K := terminalSlope p q (doubledEnergy u 0) + 1
  have hK : terminalSlope p q (doubledEnergy u 0) < K := lt_add_of_pos_right _ one_pos
  have hk := ht.const_mul K
  rw [mul_zero] at hk
  obtain ⟨d,⟨F,hF,he⟩,hd⟩ := ((h.outside hu hT hc hc' hw (h.stiffness_rate hu hT) hK 0).and
    (hk.eventually_lt_const (show 0 < 2*r by positivity))).exists
  have hempty : F = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro n hn
    have hlt := mul_lt_mul_of_pos_right hd (freq_pos n)
    have hx := (hF n hn).2
    rw [id_eq] at hx
    linarith only [hlt,hx]
  rw [hempty, Finset.sum_empty] at he
  exact hc.not_ge he

end Kirchhoff.Sharp

#print axioms Kirchhoff.Sharp.TracePair.reciprocal_cutoff
#print axioms Kirchhoff.Sharp.TracePair.superlinear
#print axioms Kirchhoff.Sharp.TracePair.no_analytic
