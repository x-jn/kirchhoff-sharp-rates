module

public import Kirchhoff.Sharp.PlateauWeight
public import Kirchhoff.Sharp.PeriodicNatural

@[expose] public section

/-!
# Failure of the quadratic transport condition

The saturated terms alone violate the quadratic bound at every geometric
ratio. For the continuous interpolant this isolates the logarithmic tail
condition from growth, the duration comparison and integrability.
-/

noncomputable section
namespace Kirchhoff.Sharp.Plateau

open Gevrey Finset Filter

theorem no_square_window {a : ℝ} {Q : Shift} {φ : ℝ → ℝ} (ha : 1 < a)
    (hφ : ∀ j : ℕ, φ (2^j) = 2^j * profile.w j)
    (hw : Window a Q φ) : ¬Q.Square a := by
  intro hg
  obtain ⟨Z,hZ,h⟩ := saturated ha hφ hw
  have ht : Tendsto (fun J : ℝ => J^2) atTop atTop :=
    tendsto_pow_atTop (by decide : 2 ≠ 0)
  obtain ⟨J,hJ,hcap⟩ := ((ht.eventually (eventually_ge_atTop (W 0))).and
    (hg.cap Z hZ.le zero_lt_one)).exists
  obtain ⟨l,n,hs,hn⟩ := h J hJ 1 zero_lt_one
  have he : (∑ j ∈ range n, min 1 ((Z * J^2 * a^l * Q.w j)^2)) = (n:ℝ) := by
    calc
      _ = ∑ _j ∈ range n, (1:ℝ) := sum_congr rfl fun j hj =>
        min_eq_left (one_le_pow₀ (hs j (mem_range.mp hj)))
      _ = _ := by simp
  exact hn.not_ge (he.symm.trans_le (hcap l (range n)))

theorem impossible_square {a : ℝ} (ha : 1 < a) {Q : Shift} (hw : Window a Q weight) :
    ¬Q.Square a := no_square_window ha dyadic hw

theorem not_logTail : ¬LogTail weight :=
  fun h => impossible_square one_lt_two window
    ((window.square_iff_logTail one_lt_two (by change 1 < (2:ℝ)*(3/4); norm_num)).mpr h)

theorem not_natural : ¬NaturalWeight weight := fun h => not_logTail h.tail

theorem independent :
    (∃ b > (1:ℝ), ∀ x ≥ (1:ℝ), 2 * weight x ≤ weight (b*x)) ∧
    (∀ x ≥ (1:ℝ), ∀ y ≥ x, weight y / y ≤ weight x / x) ∧
    MeasureTheory.IntegrableOn (fun x => weight x / x^2) (Set.Ioi 1) ∧
    ¬LogTail weight := by
  refine ⟨⟨4,by norm_num,?_⟩,?_,integrable,not_logTail⟩
  · intro x hx
    have h₀ := zero_lt_one.trans_le hx
    have h := (dilation h₀ (by norm_num : (1:ℝ) ≤ 4)).1
    have hs : Real.sqrt 4 = 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq zero_le_two]
    rwa [hs] at h
  · intro x hx y hy
    have h₀ := zero_lt_one.trans_le hx
    exact quotient h₀ (h₀.trans_le hy) hy

#print axioms no_square_window
#print axioms impossible_square
#print axioms not_logTail
#print axioms not_natural
#print axioms independent

end Kirchhoff.Sharp.Plateau
