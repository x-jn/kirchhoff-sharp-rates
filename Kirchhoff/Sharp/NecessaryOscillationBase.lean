module

public import Kirchhoff.Sharp.NecessaryPhysical

@[expose] public section

/-!
# Amplification of arbitrarily high individual modes

For any fixed late time and any strict part of the initial exponent,
arbitrarily high modes must overcome that exponent after the chosen
time. Otherwise the low modes and the summable high tail bound the
mass on the whole interval.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {X : Flow} {T d a C r : ℝ} {φ : ℝ → ℝ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

theorem mass_unbounded_after (h : X.Valid T) (hb : X.Unbounded T)
    (ha : a < T) (B : ℝ) :
    ∃ t ∈ Ico 0 T, a < t ∧ B < X.M2 t := by
  have hl : Icc 0 a ⊆ Ico 0 T := fun _ hx => ⟨hx.1,hx.2.trans_lt ha⟩
  obtain ⟨b,hb'⟩ := (isCompact_Icc.image_of_continuousOn (h.cont.mono hl)).bddAbove
  obtain ⟨t,ht,hs⟩ := hb √(max b B)
  have hm : max b B < X.M2 t := lt_of_not_ge fun hh => hs.not_ge (sqrt_le_sqrt hh)
  refine ⟨t,ht,?_,(lt_of_le_of_lt (le_max_right ..) hm)⟩
  by_contra! ht'
  have h₀ : X.M2 t ≤ b := hb' (mem_image_of_mem _ (show t ∈ Icc 0 a from ⟨ht.1,ht'⟩))
  exact hm.not_ge (h₀.trans (le_max_left ..))

/-- Individual amplified modes occur beyond every prescribed frequency. -/
theorem tail_activation (h : X.Valid T) (hb : X.Unbounded T)
    (hw : TailData X φ d) (ha : a < T) (hC : 0 < C) :
    ∃ᶠ n in atTop, ∃ t ∈ Ico 0 T, a < t ∧ 0 < X.e n 0 ∧
      C * X.e n 0 * exp (d*φ (freq n)) < X.e n t := by
  by_contra hh
  obtain ⟨N,hN⟩ := eventually_atTop.mp (not_frequently.mp hh)
  unfold TailData at hw
  let W := fun n => freq n ^ 2 * exp (d * φ (freq n)) * X.e n 0
  have hw₀ (n : ℕ) : 0 ≤ W n := mul_nonneg (by positivity) (X.e_nonneg ..)
  obtain ⟨t,ht,ha',hlarge⟩ :=
    mass_unbounded_after h hb ha (X.E * (freq N)^2 + C * ∑' n, W n)
  apply hlarge.not_ge
  have hu := ((h.energy t ht).mul_right ((freq N)^2)).add (hw.hasSum.mul_left C)
  apply le_trans _ (add_le_add_left (mul_le_mul_of_nonneg_right
    (sub_le_self X.E (by positivity : 0 ≤ (X.c t - 1)^2 / 2)) (sq_nonneg _)) _)
  rw [← hu.tsum_eq, ← (h.mass t ht).tsum_eq]
  refine (h.mass t ht).summable.tsum_le_tsum (fun n => ?_) hu.summable
  change freq n ^ 2 * X.e n t ≤ X.e n t * (freq N)^2 + C * W n
  rcases le_total n N with hl|hl
  · have hle : freq n ≤ freq N := add_le_add_left (Nat.cast_le.mpr hl) _
    apply le_trans _ (le_add_of_nonneg_right (mul_nonneg hC.le (hw₀ n)))
    rw [mul_comm _ (X.e n t)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (freq_pos n).le hle 2) (X.e_nonneg ..)
  · have he : X.e n t ≤ C * X.e n 0 * exp (d*φ (freq n)) := by
      by_contra! hgt
      refine hN n hl ⟨t,ht,ha',?_,hgt⟩
      by_contra! hzero
      have he₀ := le_antisymm hzero (X.e_nonneg n 0)
      have h₁ := h.coarse_bound n ht
      rw [he₀,mul_zero,zero_mul] at hgt h₁
      exact hgt.not_ge h₁
    apply le_trans _ (le_add_of_nonneg_left (mul_nonneg (X.e_nonneg n t) (sq_nonneg _)))
    apply (mul_le_mul_of_nonneg_left he (sq_nonneg (freq n))).trans_eq
    unfold W
    ring

/-- All polynomial moments are automatic for a smooth physical solution. -/
theorem activation (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (hb : unbounded T u)
    (hw : Data φ r u₀ u₁) (hd : 0 < d) (hd' : d < 2*r) (ha : a < T) (hC : 0 < C) :
    ∃ᶠ n in atTop, ∃ t ∈ Ico 0 T, a < t ∧ 0 < (Flow.physical T u).e n 0 ∧
      C * (Flow.physical T u).e n 0 * exp (d*φ (freq n)) < (Flow.physical T u).e n t := by
  exact tail_activation (valid hu hT) hb
    ((hw.modal hu).spend_moment hd hd' (smooth_moment hu ⟨le_rfl,hT⟩ _)) ha hC

#print axioms mass_unbounded_after
#print axioms tail_activation
#print axioms activation

end Kirchhoff.Sharp
