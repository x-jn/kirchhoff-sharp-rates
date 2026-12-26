module

public import Kirchhoff.Sharp.NecessaryDefectSplit
public import Kirchhoff.Sharp.NecessaryPhysical

@[expose] public section

/-!
# Cost bounds with the defect of the terminal energy

Any strict upper bound on the energy defect permits a cutoff with
no additive remainder, uniformly over late times and large cutoffs.
The spectral threshold remains four times the admitted radius.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {X : Flow} {T D d z r : ℝ} {φ G : ℝ → ℝ} {p q : ℕ → ℝ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

/-- A strict upper bound on the energy that can escape all finite
sets of modes. -/
def DefectBudget (X : Flow) (T D : ℝ) : Prop :=
  ∃ d < D, TailEnergyBound X T d

theorem DefectBudget.of_trace (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hl : ∀ n, Tendsto (fun t => freq n * coeff (u t) n) (𝓝[<] T) (𝓝 (p n)) ∧
      Tendsto (fun t => coeff (velocity u t) n) (𝓝[<] T) (𝓝 (q n)))
    (hp : Summable (fun n => p n ^ 2)) (hq : Summable (fun n => q n ^ 2))
    (hD : doubledEnergy u 0 - Escape.phaseEnergy 1 p q < D) :
    DefectBudget (Flow.physical T u) T D := by
  obtain ⟨d,hd,hd'⟩ := exists_between hD
  exact ⟨d,hd',TailEnergyBound.of_trace hu hT hl hp hq hd⟩

theorem DefectBudget.cutoff_tail (hD : DefectBudget X T D)
    (h : X.Valid T) (hu : X.Unbounded T) (hs : TailData X φ d)
    (hG : ∀ᶠ N in atTop, ∀ n, N ≤ freq n → G N ≤ freq n * φ (freq n))
    (hz : 0 < z) (hz' : z < 2*d) :
    ∃ a > 0, ∀ᶠ N in atTop, ∀ y ∈ Ioo 0 a,
      X.F (T-y) ≤ z * G N → X.M2 (T-y) ≤ D * N^2 := by
  obtain ⟨D₀,hD₀,hD'⟩ := hD
  obtain ⟨B,hB⟩ := hD'.split h hs
  have hd : 0 < d := by linarith only [hz,hz']
  let Q := fun t => (|X.b 0| + |X.b t| + X.F t) / 2
  have hq : ∀ᶠ t in 𝓝[<] T, Q t ≤ d/z * X.F t := by
    have hlim := (modal_ratio h hu).eventually_lt_const
      (show 1/2 < d/z from (lt_div_iff₀ hz).mpr (by linarith only [hz']))
    filter_upwards [hlim,(cumulative_diverges h hu).eventually (eventually_gt_atTop 0)]
      with t ht hF
    exact ((div_lt_iff₀ hF).mp ht).le
  have hC : ∀ᶠ t in 𝓝[<] T, ∀ N : ℝ,
      (∀ n, N ≤ freq n → Q t ≤ d * freq n * φ (freq n)) →
      X.M2 t ≤ D₀ * N^2 + B := by
    filter_upwards [Ico_mem_nhdsLT h.positive,hB] with t ht hB' N hN
    apply hB' (Q t) N hN
    intro n
    unfold Q
    rw [div_div]
    exact h.sharp_bound n ht
  have hh := Flow.remaining_eventually (T := T)
    (P := fun _ t => Q t ≤ d/z * X.F t ∧ ∀ N : ℝ,
      (∀ n, N ≤ freq n → Q t ≤ d * freq n * φ (freq n)) →
        X.M2 t ≤ D₀ * N^2 + B) (hq.and hC)
  obtain ⟨a,ha,ha'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hh
  refine ⟨a,ha,?_⟩
  filter_upwards [hG,eventually_ge_atTop (B/(D-D₀)),eventually_ge_atTop 1]
    with N hN hbound h₁ y hy hl
  have hQ : Q (T-y) ≤ d * G N :=
    ((ha' hy).1.trans (mul_le_mul_of_nonneg_left hl (div_pos hd hz).le)).trans_eq
      (by field_simp)
  have h₀ := hbound.trans (le_self_pow₀ h₁ (by decide : (2:ℕ) ≠ 0))
  apply le_trans _ (show D₀ * N^2 + B ≤ D * N^2 by
    linarith only [(div_le_iff₀ (sub_pos.mpr hD₀)).mp h₀])
  apply (ha' hy).2 N
  intro n hn
  rw [mul_assoc d]
  exact hQ.trans (mul_le_mul_of_nonneg_left (hN n hn) hd.le)

/-- A physical upper bound with no additive remainder. -/
theorem DefectBudget.cutoff (hD : DefectBudget (Flow.physical T u) T D)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (hw : Data φ r u₀ u₁)
    (hb : unbounded T u)
    (hG : ∀ᶠ N in atTop, ∀ n, N ≤ freq n → G N ≤ freq n * φ (freq n))
    (hz : 0 < z) (hz' : z < 4*r) :
    ∃ a > 0, ∀ᶠ N in atTop, ∀ y ∈ Ioo 0 a,
      I T u y ≤ z * G N → massSq u (T-y) ≤ D * N^2 := by
  obtain ⟨d,hd,hd'⟩ := exists_between (show z/2 < 2*r by linarith only [hz'])
  have ht := (hw.modal hu).spend_moment ((half_pos hz).trans hd) hd'
    (smooth_moment hu ⟨le_rfl,hT⟩ _)
  exact hD.cutoff_tail (valid hu hT) hb ht hG hz (by linarith only [hd])

#print axioms DefectBudget.of_trace
#print axioms DefectBudget.cutoff_tail
#print axioms DefectBudget.cutoff

end Kirchhoff.Sharp
