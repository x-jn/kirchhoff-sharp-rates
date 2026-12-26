module

public import Kirchhoff.Sharp.WeakTraceBound
public import Kirchhoff.Sharp.WeakTraceLoss
public import Kirchhoff.Sharp.WeakTraceGraph

@[expose] public section

/-!
# A trace criterion at the critical first moment

Boundedness of M is equivalent to conservation at the terminal state
together with finiteness of its first moment. In particular, at a trace
of this regularity a blow-up forces a defect and excludes even a strongly
convergent subsequence.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Escape Necessary Dirichlet
open scoped Topology

variable {T B : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ} {p q : ℕ → ℝ}

theorem TracePair.critical_of_bound (h : TracePair T u p q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hb : ∀ t ∈ Ico 0 T, M u t ≤ B) : Critical p q := by
  let X := Flow.physical T u
  have hv : X.Valid T := valid hu hT
  refine summable_of_sum_le (fun n => mul_nonneg (freq_pos n).le
    (add_nonneg (sq_nonneg _) (sq_nonneg _))) (c := B^2) fun F => ?_
  have hl := tendsto_finsetSum F fun n _ =>
    ((((h.coord n).1.pow 2).add ((h.coord n).2.pow 2))).const_mul (freq n)
  refine le_of_tendsto hl ?_
  filter_upwards [Ico_mem_nhdsLT hT] with t ht
  have hm := hv.mass t ht
  calc
    _ ≤ ∑ n ∈ F, freq n ^ 2 * X.e n t := by
      apply Finset.sum_le_sum
      intro n _
      have he : X.e n t = (freq n * coeff (u t) n)^2 + coeff (velocity u t) n^2 := by
        simp only [X,Flow.e,Flow.physical,mul_pow,add_comm]
      have hf : 1 ≤ freq n := le_add_of_nonneg_left (Nat.cast_nonneg _)
      rw [← he]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [hf]) (X.e_nonneg _ _)
    _ ≤ X.M2 t := (hm.summable.sum_le_tsum _ (fun n _ =>
      mul_nonneg (sq_nonneg _) (X.e_nonneg n t))).trans_eq hm.tsum_eq
    _ ≤ B^2 := by
      rw [← hv.sq ht]
      exact pow_le_pow_left₀ (sqrt_nonneg _) (hb t ht) 2

theorem TracePair.bounded_iff (h : TracePair T u p q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) :
    ¬ unbounded T u ↔ phaseEnergy 1 p q = doubledEnergy u 0 ∧ Critical p q := by
  refine ⟨?_,fun he => h.bounded_of_full_critical hu hT he.1 he.2⟩
  intro hb
  unfold unbounded at hb
  push Not at hb
  obtain ⟨B,hB⟩ := hb
  refine ⟨h.bound.antisymm (le_of_not_gt ?_),h.critical_of_bound hu hT hB⟩
  intro hg
  have hi : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hb' := hi.mul_const B
  rw [zero_mul] at hb'
  obtain ⟨d,hd,hd₁,hd₂,hd₃⟩ := ((eventually_mem_set.mpr
    (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] (0:ℝ))).and
    ((hi.eventually_lt_const hT).and ((hb'.eventually_lt_const zero_lt_one).and
      ((h.superlinear hu hT hg).1.eventually (eventually_ge_atTop 1))))).exists
  have hd₀ : 0 < d := hd
  have ht : T-d ∈ Ico 0 T := ⟨(sub_pos.mpr hd₁).le,sub_lt_self T hd₀⟩
  exact hd₂.not_ge (hd₃.trans (mul_le_mul_of_nonneg_left (hB _ ht) hd₀.le))

theorem TracePair.unbounded_iff_defect (h : TracePair T u p q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (hc : Critical p q) :
    unbounded T u ↔ phaseEnergy 1 p q < doubledEnergy u 0 :=
  ⟨fun hb => h.defect_of_critical hu hT hb hc, fun hg => by
    by_contra hb
    exact hg.ne ((h.bounded_iff hu hT).mp hb).1⟩

theorem TracePair.bounded_iff_strong (h : TracePair T u p q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) :
    ¬ unbounded T u ↔
      Tendsto (physicalPath u T hu.energy_domains) (𝓝[<] T) (𝓝 h.state) ∧ Critical p q := by
  rw [h.strong_iff hu hT,h.graph_energy,h.bounded_iff hu hT]

end Kirchhoff.Sharp

#print axioms Kirchhoff.Sharp.TracePair.bounded_iff
#print axioms Kirchhoff.Sharp.TracePair.unbounded_iff_defect
#print axioms Kirchhoff.Sharp.TracePair.bounded_iff_strong
