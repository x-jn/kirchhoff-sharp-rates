module

public import Kirchhoff.Sharp.NecessaryDefectCutoff

@[expose] public section

/-!
# Detecting a high mode from a large instantaneous mass

A strict excess over the residual energy bound at cutoff N forces a
large individual mode above N. The amplification constant is arbitrary
and fixed before passing to sufficiently large cutoffs.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {X : Flow} {T t D d C N : ℝ} {φ : ℝ → ℝ}

private theorem mode_split (hD : TailEnergyBound X T D) (h : X.Valid T)
    (hw : TailData X φ d) (hC : 0 < C) :
    ∃ A : ℝ, ∀ᶠ t in 𝓝[<] T, ∀ N : ℝ,
      (∀ n, N ≤ freq n → X.e n t ≤ C * X.e n 0 * exp (d * φ (freq n))) →
      X.M2 t ≤ D * N ^ 2 + A := by
  obtain ⟨F,hF⟩ := hD
  obtain ⟨B,hB⟩ := (F.finite_toSet.image (fun n => freq n ^ 2)).bddAbove
  let L := max B 0
  have hL : 0 ≤ L := le_max_right ..
  unfold TailData at hw
  let W (n : ℕ) := freq n ^ 2 * exp (d * φ (freq n)) * X.e n 0
  have hw₀ (n : ℕ) : 0 ≤ W n := mul_nonneg (by positivity) (X.e_nonneg ..)
  refine ⟨X.E * L + C * ∑' n, W n, ?_⟩
  filter_upwards [Ico_mem_nhdsLT h.positive,hF] with t ht hF' N hm
  let e₀ (n : ℕ) := if n ∈ F then X.e n t else 0
  have hs : HasSum e₀ (∑ n ∈ F, X.e n t) := by
    rw [show (∑ n ∈ F, X.e n t) = ∑ n ∈ F, e₀ n from
      Finset.sum_congr rfl (fun _ hn => (ite_eq_left hn).symm)]
    exact hasSum_sum_of_ne_finset_zero fun _ hn => ite_eq_right hn
  have hu := (((h.energy t ht).sub hs).mul_right (N^2)).add
    (((h.energy t ht).mul_right L).add (hw.hasSum.mul_left C))
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_right hF' (sq_nonneg N))
    (add_le_add_left (mul_le_mul_of_nonneg_right
      (sub_le_self X.E (by positivity : 0 ≤ (X.c t - 1)^2 / 2)) hL) _))
  rw [← hu.tsum_eq, ← (h.mass t ht).tsum_eq]
  refine (h.mass t ht).summable.tsum_le_tsum (fun n => ?_) hu.summable
  change freq n ^ 2 * X.e n t ≤ (X.e n t - e₀ n) * N^2 + (X.e n t * L + C * W n)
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
  · apply le_trans _ (le_add_of_nonneg_left (mul_nonneg hn (sq_nonneg N)))
    apply le_trans _ (le_add_of_nonneg_left h₀)
    apply (mul_le_mul_of_nonneg_left (hm n hl) (sq_nonneg (freq n))).trans_eq
    unfold W
    ring

/-- The high mode is located at the given time. -/
theorem DefectBudget.large_mode (hD : DefectBudget X T D) (h : X.Valid T)
    (hw : TailData X φ d) (hC : 0 < C) :
    ∃ N₀ > 0, ∀ᶠ t in 𝓝[<] T, ∀ N ≥ N₀, D * N^2 < X.M2 t →
      ∃ n, N ≤ freq n ∧ C * X.e n 0 * exp (d * φ (freq n)) < X.e n t := by
  obtain ⟨D₀,hD₀,hD'⟩ := hD
  obtain ⟨A,hA⟩ := mode_split hD' h hw hC
  refine ⟨max 1 (A/(D-D₀)),zero_lt_one.trans_le (le_max_left ..),?_⟩
  filter_upwards [hA] with t ht N hN hlarge
  by_contra! hsmall
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hN
  have ha := h₂.trans (le_self_pow₀ h₁ (by decide : (2:ℕ) ≠ 0))
  linarith only [ht N hsmall,hlarge,(div_le_iff₀ (sub_pos.mpr hD₀)).mp ha]

#print axioms DefectBudget.large_mode

end Kirchhoff.Sharp
