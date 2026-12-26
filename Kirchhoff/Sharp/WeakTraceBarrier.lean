module

public import Kirchhoff.Sharp.WeakTraceCentered
public import Kirchhoff.Sharp.AsymptoticSmooth
public import Kirchhoff.Sharp.Bands

@[expose] public section

/-!
# A pointwise necessary condition from terminal regularity and a defect

A mode with too little remaining oscillator time is controlled by the
terminal exponential envelope. In the presence of an energy defect the
escaping part therefore has a positive mass beyond that threshold, at
every sufficiently late time. Neither a special cascade nor initial
spectral decay is assumed here.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Finset Necessary Escape
open scoped Topology

variable {T r c ω : ℝ} {φ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ} {p q : ℕ → ℝ}

/-- The two coordinates are weighted displacement and velocity. -/
def TerminalData (φ : ℝ → ℝ) (r : ℝ) (p q : ℕ → ℝ) :=
  Summable (fun n => exp (2*r*φ (freq n)) * (p n^2 + q n^2))

theorem terminalData_iff {f g : ℝ → ℝ} :
    TerminalData φ r (fun n => freq n * coeff f n) (coeff g) ↔ Data φ r f g := by
  simp only [TerminalData, Data, mul_pow]

private theorem weighted_tail {F : ℕ → ℝ} (h : Summable F) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, ∀ s : Finset ℕ, (∀ n ∈ s, R ≤ freq n) → ∑ n ∈ s, F n < δ := by
  obtain ⟨S,hS⟩ := summable_iff_vanishing_norm.mp h δ hδ
  refine ⟨(S.sup id : ℕ) + (2:ℝ), fun s hs => ?_⟩
  have hd : Disjoint s S := by
    refine Finset.disjoint_left.mpr fun n hn hm => ?_
    have hle : n ≤ S.sup id := Finset.le_sup (f := id) hm
    have hr : (n:ℝ) ≤ (S.sup id : ℕ) := Nat.cast_le.mpr hle
    have hf := hs n hn
    unfold freq at hf
    linarith only [hr,hf]
  have h' := hS s hd
  rw [Real.norm_eq_abs] at h'
  exact (le_abs_self _).trans_lt h'

private theorem time_left (T : ℝ) :
    Tendsto (fun h => T-h) (𝓝[>] (0:ℝ)) (𝓝[<] T) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hi : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id'.mpr nhdsWithin_le_nhds
    simpa only [sub_zero] using hi.const_sub T
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact sub_lt_self T hh

/-- A definite part of the energy lies at frequencies whose remaining
oscillator time exceeds the terminal exponential exponent. -/
theorem TracePair.outside (h : TracePair T u p q) (hu : SmoothSolution u T u₀ u₁)
    (hT : 0 < T) (hc : 0 < c) (hc' : c < escapedMass p q (doubledEnergy u 0))
    (hw : TerminalData φ r p q) {Ω : ℝ} (hΩ : StiffnessRate T u Ω) (hω : Ω < ω) :
    ∀ R : ℝ, ∀ᶠ d in 𝓝[>] (0:ℝ), ∃ F : Finset ℕ,
      (∀ n ∈ F, R ≤ freq n ∧ 2*r*φ (freq n) < ω*freq n*d) ∧
      c ≤ ∑ n ∈ F, ((freq n * coeff (u (T-d)) n)^2 + coeff (velocity u (T-d)) n^2) := by
  classical
  obtain ⟨L,hL₁,hcmp⟩ := hΩ.2 _ hω
  have hL : 0 ≤ L := zero_le_one.trans hL₁
  have hs : Summable (fun n => exp (2*r*φ (freq n)) * (L * (p n^2 + q n^2))) := by
    unfold TerminalData at hw
    exact (hw.mul_left L).congr fun n => mul_left_comm _ _ _
  obtain ⟨m,hm₁,hm₂⟩ := exists_between hc'
  have hes := h.escapes_of_lt hu hT (hc.trans hm₁).le hm₂
  obtain ⟨R₀,htail⟩ := weighted_tail hs (sub_pos.mpr hm₁)
  intro R
  filter_upwards [(time_left T).eventually (h.compare_at_center hu hT hL₁ hcmp),
    (time_left T).eventually (hes (max R R₀))] with d ht he
  obtain ⟨F,hF,hcF⟩ := he
  let P := fun n => 2*r*φ (freq n) < ω*freq n*d
  let e := fun n => (freq n * coeff (u (T-d)) n)^2 + coeff (velocity u (T-d)) n^2
  refine ⟨F.filter P, ?_, ?_⟩
  · intro n hn
    exact ⟨(le_max_left ..).trans (hF n (mem_filter.mp hn).1), (mem_filter.mp hn).2⟩
  have hs : (∑ n ∈ F.filter (fun n => ¬ P n), e n) < m-c := by
    apply lt_of_le_of_lt _ (htail (F.filter (fun n => ¬ P n)) (fun n hn =>
      (le_max_right ..).trans (hF n (mem_filter.mp hn).1)))
    apply sum_le_sum
    intro n hn
    have hlow := le_of_not_gt (mem_filter.mp hn).2
    have he' := (ht n).1
    rw [sub_sub_cancel] at he'
    apply le_trans _ (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hlow)
      (mul_nonneg hL (add_nonneg (sq_nonneg (p n)) (sq_nonneg (q n)))))
    simpa only [e, Flow.e, Flow.physical, mul_pow, add_comm] using he'
  change m ≤ ∑ n ∈ F, e n at hcF
  change c ≤ ∑ n ∈ F.filter P, e n
  linarith only [hcF, hs, sum_filter_add_sum_filter_not F P e]

/-- Lower bounds for all spectral moments with a common positive mass
constant, valid at every late time and at every admissible real cutoff. -/
theorem TracePair.lower_cutoff (h : TracePair T u p q) (hu : SmoothSolution u T u₀ u₁)
    (hT : 0 < T) (hc : 0 < c) (hc' : c < escapedMass p q (doubledEnergy u 0))
    (hw : TerminalData φ r p q) {Ω : ℝ} (hΩ : StiffnessRate T u Ω) (hω : Ω < ω) :
    ∀ R : ℝ, ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ N : ℝ, 0 < N →
      (∀ n, R ≤ freq n → freq n ≤ N → ω*freq n*d ≤ 2*r*φ (freq n)) →
      √c * N ≤ M u (T-d) ∧ ∀ σ : ℝ, 0 < σ → c * N^(4*σ) ≤ Z σ u (T-d) := by
  have ho := h.outside hu hT hc hc' hw hΩ hω
  intro R
  filter_upwards [ho R, (time_left T).eventually (Ico_mem_nhdsLT hT)] with d hd ht N hN hlow
  obtain ⟨F,hF,hcF⟩ := hd
  have hfreq (n : ℕ) (hn : n ∈ F) : N ≤ freq n :=
    le_of_not_ge fun hle => (hF _ hn).2.not_ge (hlow n (hF _ hn).1 hle)
  have H (σ : ℝ) (hσ : 0 < σ) : c * N^(4*σ) ≤ Z σ u (T-d) := by
    have hp := (smooth_domains hu ht (1/2+σ)).1
    have hq := (smooth_domains hu ht σ).2
    rw [Z, weightedEnergy_eq hp hq]
    exact Escape.moment_lower (by positivity) hN.le hfreq hcF (summable_weightedEnergy hp hq)
  refine ⟨?_,H⟩
  have hs := Real.sqrt_le_sqrt (H (1/2) (by norm_num))
  rw [show (4:ℝ)*(1/2) = 2 by norm_num, Real.rpow_two, Real.sqrt_mul hc.le,
    Real.sqrt_sq hN.le, sqrt_Z] at hs
  exact hs

end Kirchhoff.Sharp

#print axioms Kirchhoff.Sharp.TracePair.outside
#print axioms Kirchhoff.Sharp.TracePair.lower_cutoff
