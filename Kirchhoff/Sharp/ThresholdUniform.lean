module

public import Kirchhoff.Sharp.ThresholdEnergy

@[expose] public section

/-!
# Uniform bounds and pointwise convergence

For every positive power and real logarithmic exponent, unbounded mass
rules out a uniform bound on the weighted energy. The weight may be far
below the critical one. No asymptotic law for the mass is needed.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Filter Set Necessary
open scoped Topology

variable {T γ b r : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

theorem weighted_when_large (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hγ : 0 < γ) (hr : 0 < r) (hw : Data (weight γ b) r u₀ u₁) (B : ℝ) :
    ∃ A : ℝ, ∀ t ∈ Ico 0 T, A < M u t →
      B < weightedEnergy (weight γ b) r (u t) (velocity u t) := by
  let X := Flow.physical T u
  let φ := weight γ b
  have hv : X.Valid T := valid hu hT
  have he := Real.tendsto_exp_atTop.comp (Real.tendsto_log_atTop.const_mul_atTop hr)
  obtain ⟨N,hN,h₁,h₂⟩ := ((Weighted.cutoff hγ b hr).and ((weight_dominate hγ b 1).and
    (he.eventually (eventually_gt_atTop B)))).exists
  rw [one_mul] at h₁
  have hB : B < exp (r * φ N) := lt_of_lt_of_le h₂
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h₁ hr.le))
  refine ⟨√(X.E * N^2 + 1), ?_⟩
  intro t ht hm
  have hlarge : X.E * N^2 + 1 ≤ X.M2 t :=
    le_of_not_gt fun h => hm.not_ge (Real.sqrt_le_sqrt h.le)
  have hx (n : ℕ) : Weighted.term X φ r t n =
      exp (2*r*φ (freq n)) *
        (freq n ^ 2 * coeff (u t) n ^ 2 + coeff (velocity u t) n ^ 2) :=
    congrArg _ (add_comm _ _)
  have hs : Summable (Weighted.term X φ r t) :=
    ((data_iff_initial hu ht _ _).mpr hw).congr fun n => (hx n).symm
  exact hB.trans_le ((Weighted.lower hv ht hs hr hN.2 hlarge).trans_eq (tsum_congr hx))

/-- Every fixed smooth state can have finite weighted energy although
the supremum over those same states is infinite. -/
theorem weighted_unbounded (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hγ : 0 < γ) (hr : 0 < r) (hw : Data (weight γ b) r u₀ u₁) (hb : unbounded T u) :
    (∀ t ∈ Ico 0 T, Data (weight γ b) r (u t) (velocity u t)) ∧
    ∀ B : ℝ, ∃ t ∈ Ico 0 T, B < weightedEnergy (weight γ b) r (u t) (velocity u t) := by
  refine ⟨fun _ ht => (data_iff_initial hu ht _ _).mpr hw, ?_⟩
  intro B
  obtain ⟨A,hA⟩ := weighted_when_large hu hT hγ hr hw B
  obtain ⟨t,ht,hm⟩ := hb A
  exact ⟨t,ht,hA t ht hm⟩

theorem weighted_tendsto (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hγ : 0 < γ) (hr : 0 < r) (hw : Data (weight γ b) r u₀ u₁)
    (hm : Tendsto (M u) (𝓝[<] T) atTop) :
    Tendsto (fun t => weightedEnergy (weight γ b) r (u t) (velocity u t))
      (𝓝[<] T) atTop := by
  apply tendsto_atTop.mpr
  intro B
  obtain ⟨A,hA⟩ := weighted_when_large hu hT hγ hr hw B
  filter_upwards [Ico_mem_nhdsLT hT, hm.eventually (eventually_gt_atTop A)] with t ht ht'
  exact (hA t ht ht').le

#print axioms weighted_when_large
#print axioms weighted_unbounded
#print axioms weighted_tendsto

end Kirchhoff.Sharp
