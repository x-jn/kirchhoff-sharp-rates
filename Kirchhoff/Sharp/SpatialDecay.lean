module

public import Kirchhoff.Sharp.SpatialBounds

@[expose] public section

/-!
# Exponential bounds on coefficients and absolute moments

Both components use the same radius in the squared spectral energy.
An arbitrarily small decrease of a pointwise decay exponent absorbs
the extra factor of frequency in the displacement component.
-/

noncomputable section
namespace Kirchhoff.Sharp.Spatial

open Real

variable {s r u t : ℝ} {f g : ℝ → ℝ}

theorem decay_of_data (h : GevreyData s r f g) : Decay s r f ∧ Decay s r g := by
  let W := fun n => exp (2*r*freq n^(1/s:ℝ)) *
    (freq n^2 * coeff f n^2 + coeff g n^2)
  have hw : Summable W := h
  have hw₀ (n) : 0 ≤ W n := by unfold W; positivity
  let S := ∑' n, W n
  have hS : 0 ≤ S := tsum_nonneg hw₀
  have hbound (n : ℕ) (q : ℝ) (hq : q^2 ≤ freq n^2 * coeff f n^2 + coeff g n^2) :
      exp (r * freq n^(1/s:ℝ)) * |q| ≤ √(S+1) := by
    apply Real.le_sqrt_of_sq_le
    apply le_trans _ ((hw.le_tsum n (fun j _ => hw₀ j)).trans (le_add_of_nonneg_right zero_le_one))
    rw [mul_pow, sq_abs, sq (exp _), ← exp_add, ← two_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hq (exp_pos _).le
  refine ⟨⟨√(S+1), by positivity, fun n => hbound n _ ?_⟩,
    ⟨√(S+1), by positivity, fun n => hbound n _ ?_⟩⟩
  · have hn : 1 ≤ freq n := le_add_of_nonneg_left (Nat.cast_nonneg _)
    exact (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hn)).trans
      (le_add_of_nonneg_right (sq_nonneg _))
  · exact le_add_of_nonneg_left (by positivity)

theorem Decay.pointwise (h : Decay s r f) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, |coeff f n| ≤ C * exp (-(r * freq n ^ (1/s:ℝ))) := by
  obtain ⟨C,hC,he⟩ := h
  refine ⟨C,hC,fun n => ?_⟩
  rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀' (exp_pos _)]
  exact he n

theorem Decay.squares (h : Decay s r f) (hs : 0 < s) (ht : t < r) (k : ℕ) :
    Summable (fun n => exp (2*t*freq n^(1/s:ℝ)) * (freq n^k * coeff f n^2)) := by
  obtain ⟨C,hC,he⟩ := h.pointwise
  have hh := summable_tail hs (mul_pos zero_lt_two (sub_pos.mpr ht)) k
  refine Summable.of_nonneg_of_le (fun n => by have := freq_pos n; positivity) ?_
    (hh.mul_left (C^2))
  intro n
  have hn := freq_pos n
  have hp := pow_le_pow_left₀ (abs_nonneg _) (he n) 2
  rw [sq_abs] at hp
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp
    (pow_nonneg hn.le k)) (exp_pos (2*t*freq n^(1/s:ℝ))).le).trans_eq
  let z := freq n^(1/s:ℝ)
  calc
    _ = C^2 * (freq n^k * (exp (2*t*z) * exp (-(r*z)) * exp (-(r*z)))) := by
      unfold z
      ring
    _ = _ := by
      rw [← exp_add, ← exp_add, show 2*t*z + -(r*z) + -(r*z) = -(2*(r-t)*z) by ring]

theorem data_of_decay (hf : Decay s r f) (hg : Decay s u g) (hs : 0 < s)
    (hrt : t < r) (hut : t < u) : GevreyData s t f g := by
  apply ((hf.squares hs hrt 2).add (hg.squares hs hut 0)).congr
  intro n
  rw [pow_zero, one_mul, mul_add]

theorem Decay.moments (h : Decay s r f) (hs : 0 < s) (hr : 0 < r) :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ k : ℕ,
      Summable (fun n => freq n^k * |coeff f n|) ∧
      (∑' n, freq n^k * |coeff f n|) ≤ C * A^k * (k.factorial:ℝ)^s := by
  obtain ⟨D,hD,he⟩ := h.pointwise
  let E := fun n => exp (-(r/2 * freq n^(1/s:ℝ)))
  have hE : Summable E := by
    simpa only [pow_zero, one_mul, E] using summable_tail hs (half_pos hr) 0
  let C := |D * ∑' n, E n| + 1
  let A := (s/(r/2))^s
  have hA : 0 < A := by unfold A; positivity
  refine ⟨C,A,by unfold C; positivity,hA,fun k => ?_⟩
  let B := A^k * (k.factorial:ℝ)^s
  have hB : 0 ≤ B := by unfold B; positivity
  have hb (n : ℕ) : freq n^k * |coeff f n| ≤ D * B * E n := by
    let z := freq n^(1/s:ℝ)
    apply (mul_le_mul (moment_le hs (half_pos hr) (freq_pos n) k)
      (he n) (abs_nonneg _) (by positivity)).trans_eq
    change B * exp (r/2*z) * (D * exp (-(r*z))) = D * B * exp (-(r/2*z))
    rw [show -(r/2*z) = r/2*z + -(r*z) by ring, exp_add]
    ring
  have hsum := hE.mul_left (D*B)
  have hmain := Summable.of_nonneg_of_le
    (fun n => mul_nonneg (pow_nonneg (freq_pos n).le k) (abs_nonneg _)) hb hsum
  refine ⟨hmain,(hmain.tsum_le_tsum hb hsum).trans ?_⟩
  rw [tsum_mul_left, mul_right_comm, mul_assoc C]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) hB

#print axioms decay_of_data
#print axioms data_of_decay
#print axioms Decay.moments

end Kirchhoff.Sharp.Spatial
