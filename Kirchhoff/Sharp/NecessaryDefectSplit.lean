module

public import Kirchhoff.Sharp.NecessaryWeight
public import Kirchhoff.Sharp.WeakTraceData

@[expose] public section

/-!
# The energy remaining beyond a fixed finite set

A terminal coordinate limit leaves at most the energy defect available
to the high frequencies. Subtracting the nonlinear strain energy of
the finite projection gives a one-sided estimate. The cross term with
the remaining strain is nonnegative.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {X : Flow} {T D d : ℝ} {φ : ℝ → ℝ} {p q : ℕ → ℝ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

/-- Near the terminal time the energy outside some fixed finite set
of modes is at most D. The nonlinear strain is charged in full. -/
def TailEnergyBound (X : Flow) (T D : ℝ) : Prop :=
  ∃ F : Finset ℕ, ∀ᶠ t in 𝓝[<] T,
    X.E - (X.c t - 1)^2 / 2 - (∑ n ∈ F, X.e n t) ≤ D

theorem TailEnergyBound.of_trace (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hl : ∀ n, Tendsto (fun t => freq n * coeff (u t) n) (𝓝[<] T) (𝓝 (p n)) ∧
      Tendsto (fun t => coeff (velocity u t) n) (𝓝[<] T) (𝓝 (q n)))
    (hp : Summable (fun n => p n ^ 2)) (hq : Summable (fun n => q n ^ 2))
    (hD : doubledEnergy u 0 - Escape.phaseEnergy 1 p q < D) :
    TailEnergyBound (Flow.physical T u) T D := by
  have h₁ : Tendsto (fun F : Finset ℕ => ∑ n ∈ F, p n ^ 2)
      atTop (𝓝 (∑' n, p n ^ 2)) := hp.hasSum
  have h₂ : Tendsto (fun F : Finset ℕ => ∑ n ∈ F, q n ^ 2)
      atTop (𝓝 (∑' n, q n ^ 2)) := hq.hasSum
  have he : Tendsto (Escape.cutEnergy 1 p q) atTop (𝓝 (Escape.phaseEnergy 1 p q)) :=
    (h₂.add (h₁.const_mul 1)).add ((h₁.pow 2).div_const 2)
  obtain ⟨F,hF⟩ := (he.eventually_const_lt
    (show doubledEnergy u 0 - D < Escape.phaseEnergy 1 p q by linarith only [hD])).exists
  let P := fun t n => freq n * coeff (u t) n
  let Q := fun t n => coeff (velocity u t) n
  have hp' : Tendsto (fun t => ∑ n ∈ F, P t n ^ 2) (𝓝[<] T) (𝓝 (∑ n ∈ F, p n ^ 2)) :=
    tendsto_finsetSum F fun n _ => (hl n).1.pow 2
  have hq' : Tendsto (fun t => ∑ n ∈ F, Q t n ^ 2) (𝓝[<] T) (𝓝 (∑ n ∈ F, q n ^ 2)) :=
    tendsto_finsetSum F fun n _ => (hl n).2.pow 2
  have hc : Tendsto (fun t => Escape.cutEnergy 1 (P t) (Q t) F)
      (𝓝[<] T) (𝓝 (Escape.cutEnergy 1 p q F)) :=
    (hq'.add (hp'.const_mul 1)).add ((hp'.pow 2).div_const 2)
  refine ⟨F,?_⟩
  filter_upwards [Ico_mem_nhdsLT hT, hc.eventually_const_lt hF] with t ht hcut
  let X := Flow.physical T u
  have hsum : (∑ n ∈ F, X.e n t) = (∑ n ∈ F, Q t n ^ 2) + ∑ n ∈ F, P t n ^ 2 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    simp only [X,Flow.e,Flow.physical,Q,P,mul_pow]
  have hstrain := strain_hasSum hu t ht
  have hs : ∑ n ∈ F, P t n ^ 2 ≤ X.c t - 1 :=
    (hstrain.summable.sum_le_tsum F (fun _ _ => sq_nonneg _)).trans_eq hstrain.tsum_eq
  have hsq := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hs 2
  change doubledEnergy u 0 - (X.c t - 1)^2 / 2 - (∑ n ∈ F, X.e n t) ≤ D
  rw [hsum]
  rw [Escape.cutEnergy,one_mul] at hcut
  linarith only [hcut,hsq]

/-- A frequency split with a finite set removed from the leading
coefficient. This set contributes at most a constant to the mass. -/
theorem TailEnergyBound.split (hD : TailEnergyBound X T D) (h : X.Valid T)
    (hw : TailData X φ d) :
    ∃ A : ℝ, ∀ᶠ t in 𝓝[<] T, ∀ Q N : ℝ,
      (∀ n, N ≤ freq n → Q ≤ d * freq n * φ (freq n)) →
      (∀ n, X.e n t ≤ X.C * X.e n 0 * exp (Q / freq n)) →
      X.M2 t ≤ D * N ^ 2 + A := by
  obtain ⟨F,hF⟩ := hD
  obtain ⟨B,hB⟩ := (F.finite_toSet.image (fun n => freq n ^ 2)).bddAbove
  let L := max B 0
  have hL : 0 ≤ L := le_max_right ..
  unfold TailData at hw
  let W (n : ℕ) := freq n ^ 2 * exp (d * φ (freq n)) * X.e n 0
  have hw₀ (n : ℕ) : 0 ≤ W n := mul_nonneg (by positivity) (X.e_nonneg ..)
  have hC : 0 < X.C := zero_lt_one.trans_le h.C_ge
  refine ⟨X.E * L + X.C * ∑' n, W n, ?_⟩
  filter_upwards [Ico_mem_nhdsLT h.positive,hF] with t ht hF' Q N hQ hm
  let e₀ (n : ℕ) := if n ∈ F then X.e n t else 0
  have hs : HasSum e₀ (∑ n ∈ F, X.e n t) := by
    rw [show (∑ n ∈ F, X.e n t) = ∑ n ∈ F, e₀ n from
      Finset.sum_congr rfl (fun _ hn => (ite_eq_left hn).symm)]
    exact hasSum_sum_of_ne_finset_zero fun _ hn => ite_eq_right hn
  have hu := (((h.energy t ht).sub hs).mul_right (N^2)).add
    (((h.energy t ht).mul_right L).add (hw.hasSum.mul_left X.C))
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_right hF' (sq_nonneg N))
    (add_le_add_left (mul_le_mul_of_nonneg_right
      (sub_le_self X.E (by positivity : 0 ≤ (X.c t - 1)^2 / 2)) hL) _))
  rw [← hu.tsum_eq, ← (h.mass t ht).tsum_eq]
  refine (h.mass t ht).summable.tsum_le_tsum (fun n => ?_) hu.summable
  change freq n ^ 2 * X.e n t ≤ (X.e n t - e₀ n) * N^2 + (X.e n t * L + X.C * W n)
  have hx := freq_pos n
  have hn := X.e_nonneg n t
  have h₀ := mul_nonneg hn hL
  have h₁ := mul_nonneg hC.le (hw₀ n)
  by_cases hf : n ∈ F
  · have hh : freq n ^ 2 ≤ B := hB (mem_image_of_mem _ hf)
    rw [show e₀ n = X.e n t from ite_eq_left hf,sub_self,zero_mul,zero_add,mul_comm _ (X.e n t)]
    exact (mul_le_mul_of_nonneg_left (hh.trans (le_max_left ..)) hn).trans
      (le_add_of_nonneg_right h₁)
  rw [show e₀ n = 0 from ite_eq_right hf,sub_zero]
  rcases le_total (freq n) N with hl|hl
  · apply le_trans _ (le_add_of_nonneg_right (add_nonneg h₀ h₁))
    rw [mul_comm _ (X.e n t)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hl 2) hn
  · have he : Q / freq n ≤ d * φ (freq n) := by
      rw [div_le_iff₀ hx, mul_right_comm]
      exact hQ n hl
    apply le_trans _ (le_add_of_nonneg_left (mul_nonneg hn (sq_nonneg N)))
    apply le_trans _ (le_add_of_nonneg_left h₀)
    calc
      _ ≤ freq n ^ 2 * (X.C * X.e n 0 * exp (d * φ (freq n))) := by
          apply mul_le_mul_of_nonneg_left ((hm n).trans ?_) (sq_nonneg _)
          exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr he)
            (mul_nonneg hC.le (X.e_nonneg ..))
      _ = X.C * W n := by unfold W; ring

#print axioms TailEnergyBound.of_trace
#print axioms TailEnergyBound.split

end Kirchhoff.Sharp
