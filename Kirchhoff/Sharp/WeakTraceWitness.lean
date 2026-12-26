module

public import Kirchhoff.Sharp.WeakTracePacket

@[expose] public section

/-!
# Localization by comparison with individual terminal amplitudes

Every mode in the packet can be required to exceed any fixed
multiple of its weighted terminal energy.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Finset Necessary
open scoped Topology

variable {T a c r : ℝ} {φ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
  {u₀ u₁ : ℝ → ℝ} {p q : ℕ → ℝ}

theorem TracePair.amplified_packet (h : TracePair T u p q) (hu : SmoothSolution u T u₀ u₁)
    (hT : 0 < T) (ha : 0 < a) (hc : 0 < c) (hm : a+c < escapedMass p q (doubledEnergy u 0))
    (hw : TerminalData φ r p q) (R K : ℝ) :
    let X := Flow.physical T u
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∃ F : Finset ℕ,
      (∀ n ∈ F, R ≤ freq n ∧ freq n < M u (T-d)/√a ∧
        exp (2*r*φ (freq n)) * (K * (p n^2 + q n^2)) < X.e n (T-d)) ∧
      c ≤ ∑ n ∈ F, X.e n (T-d) := by
  intro X
  let g := fun n => exp (2*r*φ (freq n)) * (K * (p n^2 + q n^2))
  have hg : Summable g := by
    unfold TerminalData at hw
    exact (hw.mul_left K).congr fun n => mul_left_comm _ _ _
  obtain ⟨ε,hε,hε'⟩ := exists_between (sub_pos.mpr hm)
  obtain ⟨S,hS⟩ := summable_iff_vanishing_norm.mp hg ε hε
  let R₀ : ℝ := (S.sup id : ℕ) + (2:ℝ)
  have hm' : a+(c+ε) < escapedMass p q (doubledEnergy u 0) := by linarith only [hε']
  have he := h.terminal_packet hu hT ha (add_pos hc hε) hm' hw (h.stiffness_rate hu hT)
    (lt_add_of_pos_right _ one_pos) (max R R₀)
  filter_upwards [he] with d hd
  obtain ⟨F,hF,hcF⟩ := hd
  let e := fun n => X.e n (T-d)
  let P := fun n => g n < e n
  refine ⟨F.filter P,?_,?_⟩
  · intro n hn
    obtain ⟨hn,hpn⟩ := mem_filter.mp hn
    exact ⟨(le_max_left ..).trans (hF _ hn).1,(hF _ hn).2.1,hpn⟩
  have hd' : Disjoint (F.filter (fun n => ¬ P n)) S := by
    refine Finset.disjoint_left.mpr fun n hn hs => ?_
    have hf := (le_max_right ..).trans (hF n (mem_filter.mp hn).1).1
    have hl : n ≤ S.sup id := Finset.le_sup (f := id) hs
    have hh : (n:ℝ) ≤ (S.sup id : ℕ) := Nat.cast_le.mpr hl
    unfold R₀ freq at hf
    linarith only [hf,hh]
  have hs : ∑ n ∈ F.filter (fun n => ¬ P n), e n < ε := by
    have htail := hS _ hd'
    rw [Real.norm_eq_abs] at htail
    apply lt_of_le_of_lt _ ((le_abs_self _).trans_lt htail)
    exact sum_le_sum (fun _ hn => le_of_not_gt (mem_filter.mp hn).2)
  have hmF : c+ε ≤ ∑ n ∈ F, e n := by
    simpa only [X,e,Flow.e,Flow.physical,mul_pow,add_comm] using hcF
  change c ≤ ∑ n ∈ F.filter P, e n
  linarith only [hmF,hs,sum_filter_add_sum_filter_not F P e]

end Kirchhoff.Sharp

#print axioms Kirchhoff.Sharp.TracePair.amplified_packet
