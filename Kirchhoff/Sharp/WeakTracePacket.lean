module

public import Kirchhoff.Sharp.WeakTraceLoss
public import Kirchhoff.Sharp.WeakTraceRates

@[expose] public section

/-!
# Terminal spectral localization and an implicit pointwise clock

The modal mass beyond M/√a is bounded by a. Removing it from the
escaping part leaves a definite mass at frequencies simultaneously
bounded by M/√a and excluded by the terminal barrier. The result
also applies when the sampled weight is irregular.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary Escape Finset
open scoped Topology

variable {T a b c r R γ Ω ω : ℝ} {φ : ℝ → ℝ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ} {p q : ℕ → ℝ}

private theorem tail_above_mass {X : Flow} {t : ℝ} (hv : X.Valid T) (ht : t ∈ Ico 0 T)
    (ha : 0 < a) (hm : 0 < X.M t) {F : Finset ℕ} (hF : ∀ n ∈ F, X.M t / √a ≤ freq n) :
    ∑ n ∈ F, X.e n t ≤ a := by
  have h₂ : (∑ n ∈ F, X.e n t) * (X.M t / √a)^2 ≤ X.M t ^ 2 := by
    rw [hv.sq ht]
    rw [Finset.sum_mul]
    refine le_trans ?_ (((hv.mass t ht).summable.sum_le_tsum F (fun n _ =>
      mul_nonneg (sq_nonneg _) (X.e_nonneg n t))).trans_eq (hv.mass t ht).tsum_eq)
    apply sum_le_sum
    intro n hn
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (hF n hn) 2) (X.e_nonneg n t)
  rw [div_pow,sq_sqrt ha.le,← mul_div_assoc] at h₂
  have h₃ := (div_le_iff₀ ha).mp h₂
  rw [mul_comm (X.M t^2)] at h₃
  exact (mul_le_mul_iff_left₀ (pow_pos hm 2)).mp h₃

theorem TracePair.terminal_packet (h : TracePair T u p q) (hu : SmoothSolution u T u₀ u₁)
    (hT : 0 < T) (ha : 0 < a) (hc : 0 < c) (hm : a+c < escapedMass p q (doubledEnergy u 0))
    (hw : TerminalData φ r p q) (hΩ : StiffnessRate T u Ω) (hω : Ω < ω) (R : ℝ) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∃ F : Finset ℕ,
      (∀ n ∈ F, R ≤ freq n ∧ freq n < M u (T-d)/√a ∧ 2*r*φ (freq n) < ω*freq n*d) ∧
      c ≤ ∑ n ∈ F, ((freq n * coeff (u (T-d)) n)^2 + coeff (velocity u (T-d)) n^2) := by
  have hg : phaseEnergy 1 p q < doubledEnergy u 0 := by
    have hm₀ := (add_pos ha hc).trans hm
    rw [lt_escapedMass_iff le_rfl] at hm₀
    linarith only [hm₀]
  have hM := (h.superlinear hu hT hg).1.eventually (eventually_gt_atTop 0)
  filter_upwards [h.outside hu hT (add_pos ha hc) hm hw hΩ hω R,hM,Ioo_mem_nhdsGT hT]
    with d hd hpos hdT
  have ht : T-d ∈ Ico 0 T := ⟨(sub_pos.mpr hdT.2).le,sub_lt_self T hdT.1⟩
  have hm' : 0 < M u (T-d) := pos_of_mul_pos_right hpos hdT.1.le
  obtain ⟨F,hF,hcF⟩ := hd
  let P := fun n => freq n < M u (T-d)/√a
  let e := fun n => (freq n * coeff (u (T-d)) n)^2 + coeff (velocity u (T-d)) n^2
  refine ⟨F.filter P,?_,?_⟩
  · intro n hn
    obtain ⟨hn,hpn⟩ := mem_filter.mp hn
    exact ⟨(hF n hn).1,hpn,(hF n hn).2⟩
  have hs : (∑ n ∈ F.filter (fun n => ¬ P n), e n) ≤ a := by
    have hh := tail_above_mass (valid hu hT) ht ha hm'
      (F := F.filter (fun n => ¬ P n)) (fun _ hn => le_of_not_gt (mem_filter.mp hn).2)
    simpa only [e,Flow.e,Flow.physical,mul_pow,add_comm] using hh
  change a+c ≤ ∑ n ∈ F, e n at hcF
  change c ≤ ∑ n ∈ F.filter P, e n
  linarith only [hcF,hs,sum_filter_add_sum_filter_not F P e]

/-- For an eventually decreasing quotient, a lower clock in terms of
the instantaneous norm holds throughout the final interval. -/
theorem TracePair.terminal_clock (h : TracePair T u p q) (hu : SmoothSolution u T u₀ u₁)
    (hT : 0 < T) (ha : 0 < a) (hm : a < escapedMass p q (doubledEnergy u 0))
    (hr : 0 < r) (hw : TerminalData φ r p q) (hW : AntitoneOn (fun x => φ x / x) (Ici R))
    (hΩ : StiffnessRate T u Ω) (hω : Ω < ω) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), 2*r*(φ (M u (T-d)/√a) / (M u (T-d)/√a)) < ω*d := by
  obtain ⟨c,hc,hc'⟩ := exists_between (sub_pos.mpr hm)
  have ha' : a+c < escapedMass p q (doubledEnergy u 0) := by linarith only [hc']
  filter_upwards [h.terminal_packet hu hT ha hc ha' hw hΩ hω R] with d hd
  obtain ⟨F,hF,hcF⟩ := hd
  have hf : F.Nonempty := Finset.ne_empty_iff_nonempty.mp fun h₀ => by
    rw [h₀,sum_empty] at hcF
    exact hc.not_ge hcF
  obtain ⟨n,hn⟩ := hf
  obtain ⟨h₁,h₂,h₃⟩ := hF n hn
  have hh := hW h₁ (h₁.trans h₂.le) h₂.le
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*r by positivity))
  change 2*r*(φ (freq n)/freq n) < ω*d
  rw [← mul_div_assoc,div_lt_iff₀ (freq_pos n)]
  linarith only [h₃]

end Kirchhoff.Sharp

#print axioms Kirchhoff.Sharp.TracePair.terminal_packet
#print axioms Kirchhoff.Sharp.TracePair.terminal_clock
