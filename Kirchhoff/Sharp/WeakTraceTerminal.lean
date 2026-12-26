module

public import Kirchhoff.Sharp.WeakTraceCriterion
public import Kirchhoff.Sharp.WeakTraceDefect
public import Kirchhoff.Sharp.WeakTraceIntegral

@[expose] public section

/-!
# Terminal growth and radius theorems

All results here concern the terminal state of an arbitrary smooth
solution with unbounded second moment. The initial spectrum is unrestricted.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary Escape Dirichlet
open scoped Topology

variable {T γ b r B : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ} {p q : ℕ → ℝ}

theorem TracePair.no_analytic_of_unbounded (h : TracePair T u p q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (hb : unbounded T u) (hr : 0 < r) :
    ¬ TerminalData id r p q := by
  intro hw
  have he : weight 1 0 = id := by ext x; simp [weight]
  have hc := (show TerminalData (weight 1 0) r p q by rw [he]; exact hw).critical_power_log
    one_pos hr
  exact h.no_analytic hu hT (h.defect_of_critical hu hT hb hc) hr hw

/-- The pointwise estimate and its integrated companion use only the
radius at the terminal state, with no further defect hypothesis. -/
theorem TracePair.terminal_power_log (h : TracePair T u p q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (hb : unbounded T u)
    (hγ : 0 < γ) (hγ' : γ < 1) (hr : 0 < r) (hw : TerminalData (weight γ b) r p q) :
    let m := escapedMass p q (doubledEnergy u 0)
    let ω := terminalSlope p q (doubledEnergy u 0)
    let k := (1+γ)/(1-γ)
    0 < phaseEnergy 1 p q ∧ phaseEnergy 1 p q < doubledEnergy u 0 ∧
    NoStrongTrace u T ∧ 0 < m ∧
    (∃ A > 0, ω/(2*r) < A^(γ-1) * (1/(1-γ):ℝ)^b) ∧
    ∀ a : ℝ, 0 < a → a < m → ∀ B > 0, ω/(2*r) < B^(γ-1) * (1/(1-γ):ℝ)^b →
    ∀ τ : ℝ, τ < a*B^2/k →
      ∀ᶠ d in 𝓝[>] (0:ℝ), √a * (B * rate γ b d) ≤ M u (T-d) ∧
        (∀ σ : ℝ, 0 < σ → a * (B * rate γ b d)^(4*σ) ≤ Z σ u (T-d)) ∧
        τ * profileTime k (2*b/(1-γ)) d ≤ I T u d := by
  intro m ω k
  have hg := h.defect_of_critical hu hT hb (hw.critical_power_log hγ hr)
  have hd := (h.defect_iff hu hT).mp (by rw [h.graph_energy]; exact hg)
  have hp := one_div_pos.mpr (sub_pos.mpr hγ')
  have ht := (tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hγ')).const_mul_atTop
    (Real.rpow_pos_of_pos hp b)
  obtain ⟨A,hA,hs⟩ := ((eventually_mem_set.mpr (self_mem_nhdsWithin :
    Ioi (0:ℝ) ∈ 𝓝[>] (0:ℝ))).and
    (ht.eventually (eventually_gt_atTop (ω/(2*r))))).exists
  refine ⟨(h.positive_iff hu hT).mpr ((valid hu hT).E_pos hb),hg,hd,escapedMass_pos hg,
    ⟨A,hA,by rw [mul_comm (A^(γ-1))]; exact hs⟩,?_⟩
  intro a ha ha' B hB hscale τ hτ
  have h₁ := h.pointwise_scale hu hT ha ha' hγ hγ' hr hw B hB hscale
  have h₂ := h.terminal_integral_scale hu hT hγ hγ' hr hw ha ha' hB hscale hτ
  filter_upwards [h₁,h₂] with d hd₁ hd₂
  exact ⟨hd₁.1,hd₁.2,hd₂⟩

/-- Either kind of frequent upper estimate bounds the actual supremum of
the radii at a terminal vector represented by functions f and g. -/
theorem terminal_radius_of_upper_at {f g : ℝ → ℝ}
    (h : TracePair T u (fun n => freq n * coeff f n) (coeff g))
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (hb : unbounded T u)
    {ω : ℝ} (hω : StiffnessRate T u ω)
    (hγ : 0 < γ) (hγ' : γ < 1) (hr : 0 < r) (hw : Data (weight γ b) r f g)
    (hB : 0 < B) (hupper :
      (∃ᶠ d in 𝓝[>] (0:ℝ), M u (T-d) ≤ B * rate γ b d) ∨
      (∃ᶠ d in 𝓝[>] (0:ℝ), I T u d ≤
        (B^2 / ((1+γ)/(1-γ))) * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) d)) :
    let m := escapedMass (fun n => freq n * coeff f n) (coeff g) (doubledEnergy u 0)
    let U := terminalBound γ b B m ω
    IsLUB (radii (weight γ b) f g) (radius (weight γ b) f g) ∧
    r ≤ radius (weight γ b) f g ∧ radius (weight γ b) f g ≤ U ∧
    (∀ R > U, Threshold (weight γ b) r R f g) ∧ OrderThreshold γ b f g := by
  intro m U
  have hc := (terminalData_iff.mpr hw).critical_power_log hγ hr
  have hg := h.defect_of_critical hu hT hb hc
  have hupp (s : ℝ) (hs : Data (weight γ b) s f g) : s ≤ U := by
    rcases hupper with hm | hi
    · exact h.terminal_radius_le_at hu hT hω hg hγ hγ' hB hm (terminalData_iff.mpr hs)
    · by_cases hs' : 0 < s
      · exact h.terminal_radius_integral_at hu hT hω hb hγ hγ' hB hi hs' (terminalData_iff.mpr hs)
      · exact (le_of_not_gt hs').trans (hr.le.trans
          (h.terminal_radius_integral_at hu hT hω hb hγ hγ' hB hi hr (terminalData_iff.mpr hw)))
  have hth (R : ℝ) (hR : U < R) : Threshold (weight γ b) r R f g :=
    Threshold.of_bounds hr hw fun s hs hd => (hR.trans_le hs).not_ge (hupp s hd)
  have ht := hth (U+1) (lt_add_of_pos_right _ one_pos)
  exact ⟨ht.isLUB hr,ht.2.2.1,(ht.isLUB hr).2 (fun s hs => hupp s hs.2),hth,ht.orders hr⟩

theorem terminal_radius_of_upper {f g : ℝ → ℝ}
    (h : TracePair T u (fun n => freq n * coeff f n) (coeff g))
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (hb : unbounded T u)
    (hγ : 0 < γ) (hγ' : γ < 1) (hr : 0 < r) (hw : Data (weight γ b) r f g)
    (hB : 0 < B) (hupper :
      (∃ᶠ d in 𝓝[>] (0:ℝ), M u (T-d) ≤ B * rate γ b d) ∨
      (∃ᶠ d in 𝓝[>] (0:ℝ), I T u d ≤
        (B^2 / ((1+γ)/(1-γ))) * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) d)) :
    let m := escapedMass (fun n => freq n * coeff f n) (coeff g) (doubledEnergy u 0)
    let U := terminalBound γ b B m (terminalSlope (fun n => freq n * coeff f n) (coeff g) (doubledEnergy u 0))
    IsLUB (radii (weight γ b) f g) (radius (weight γ b) f g) ∧
    r ≤ radius (weight γ b) f g ∧ radius (weight γ b) f g ≤ U ∧
    (∀ R > U, Threshold (weight γ b) r R f g) ∧ OrderThreshold γ b f g := by
  exact terminal_radius_of_upper_at h hu hT hb (h.stiffness_rate hu hT) hγ hγ' hr hw hB hupper

end Kirchhoff.Sharp

#print axioms Kirchhoff.Sharp.TracePair.no_analytic_of_unbounded
#print axioms Kirchhoff.Sharp.TracePair.terminal_power_log
#print axioms Kirchhoff.Sharp.terminal_radius_of_upper
