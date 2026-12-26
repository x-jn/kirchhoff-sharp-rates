module

public import Kirchhoff.Sharp.Window
public import Kirchhoff.Gevrey.ScaleDecay
public import Kirchhoff.Gevrey.NearWeights

@[expose] public section

/-!
# The spectral weight on arbitrary multiplicative windows

The weight is evaluated at the physical frequency. Both constants in
its comparison with the rounded clock can depend on the fixed integer
dilation. Neither depends on the index or the cutoff.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Scale

open Real Filter
open Cascade (Label)
open Cascade.Frequencies (fill_map summable_fill_iff)

variable {φ : ℝ → ℝ} {a U V r Z : ℝ} {L : Shift} {J : ℕ}

/-- A sharp prefactor for the entire sum, for any fixed frequency weight. -/
theorem eventually_sharp (ha : 1 < a) (hL : L.Square a) (hg : 1 < a * L.d)
    (hr : 0 < r) (hZ : 0 < Z) :
    ∀ᶠ J : ℕ in atTop,
      Summable (fun j : ℕ => Z^j * rad a L r J j) ∧
      (∑' j : ℕ, Z^j * rad a L r J j) ≤ 2 * exp (-r*(J:ℝ)^2) := by
  have hq : 0 < ratio a L - 1 := sub_pos.mpr hg
  have ht : Tendsto (fun J : ℕ => r * (ratio a L - 1) * (J:ℝ)^2) atTop atTop :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (mul_pos hr hq)
  filter_upwards [ht.eventually (eventually_ge_atTop (log Z - log (1/2)))] with J hJ
  have hu (j : ℕ) : Z^j * rad a L r J j ≤ (1/2)^j * exp (-r*(J:ℝ)^2) := by
    have hw : Z^j = exp ((j:ℝ) * log Z) := by rw [Real.exp_natCast_mul, Real.exp_log hZ]
    have hh : (1/2 : ℝ)^j = exp ((j:ℝ) * log (1/2)) := by
      rw [Real.exp_natCast_mul, Real.exp_log (by norm_num : (0:ℝ) < 1/2)]
    rw [hw, hh, rad, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hJ (Nat.cast_nonneg (α := ℝ) j),
      mul_le_mul_of_nonneg_left (H_linear ha hL hg J j) hr.le]
  have hs := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_right (exp (-r*(J:ℝ)^2))
  have hf := Summable.of_nonneg_of_le (fun j => mul_nonneg (by positivity) (rad_pos ..).le) hu hs
  refine ⟨hf, (hf.tsum_le_tsum hu hs).trans_eq ?_⟩
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
  norm_num

/-- The two-sided comparison includes all rounded labels. -/
theorem phi_compare (hW : Sharp.Window a L φ) (ha : 1 < a) (hL : L.Square a) (hg : 1 < a * L.d)
    (hJ : 1 ≤ J) (hV : 0 < V) (hU : 0 < U) :
    ∃ c > 0, ∃ C > 0, ∀ (j : ℕ) (x : ℝ), V * a^j ≤ x → x ≤ U * a^j →
      c * H a L J j ≤ φ x ∧ φ x ≤ C * H a L J j :=
  by
    obtain ⟨c,hc,C,hC,h⟩ := hW V hV U hU
    have hj : 0 < (J:ℝ) := Nat.cast_pos.mpr hJ
    refine ⟨c / (2 * (J:ℝ)^2), by positivity, C / (J:ℝ)^2, by positivity, ?_⟩
    intro j x hl hu
    obtain ⟨hx,hy⟩ := h j x hl hu
    constructor
    · apply le_trans _ hx
      apply (mul_le_mul_of_nonneg_left ((clock ha hL hg hJ).upper j)
        (by positivity : 0 ≤ c / (2 * (J:ℝ)^2))).trans_eq
      unfold FarSum.profile
      field_simp
    · apply hy.trans
      apply le_trans _ (mul_le_mul_of_nonneg_left (H_lower a L J j)
        (by positivity : 0 ≤ C / (J:ℝ)^2))
      unfold FarSum.profile
      exact le_of_eq (by field_simp)

/-- A positive radius for the full zero-extended envelope. -/
theorem phi_envelope (hW : Sharp.Window a L φ) (ha : 1 < a) (hL : L.Square a) (hg : 1 < a * L.d)
    (hJ : 1 ≤ J) (hr : 0 < r) (hV : 0 < V) (hU : 0 < U) {e : Label ↪ ℕ}
    (hf : ∀ i, V * a^i.1 ≤ freq (e i) ∧ freq (e i) ≤ U * a^i.1) (A : ℝ) :
    ∃ t > 0, Summable (fun n => exp (2 * t * φ (freq n)) *
      NearWeights.envelope e (H a L J) A r n ^ 2) := by
  obtain ⟨_, _, C, hC, h⟩ := phi_compare hW ha hL hg hJ hV hU
  let t := r / (2*C)
  have ht : 0 < t := by unfold t; positivity
  have ht' : 2 * t * C = r := by unfold t; field_simp
  have h₀ := NearWeights.lower_of_clock ha hL (clock ha hL hg hJ)
  have hs := (Terminal.GaussianMajorant.summable_labels (h₀.summable_decay hr)
    (fun _ => (Real.exp_pos _).le)).mul_left (A^2)
  refine ⟨t, ht, ?_⟩
  unfold NearWeights.envelope
  rw [fill_map e _ (fun n y => exp (2 * t * φ (freq n)) * y ^ 2) (by simp), summable_fill_iff]
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ hs
  intro i
  have hu := mul_le_mul_of_nonneg_left (h _ _ (hf i).1 (hf i).2).2
    (by positivity : 0 ≤ 2*t)
  rw [← mul_assoc, ht'] at hu
  rw [mul_pow, mul_left_comm, ← Real.exp_natCast_mul,
    ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [Real.exp_le_exp, Nat.cast_ofNat]
  linarith only [hu]

#print axioms eventually_sharp
#print axioms phi_compare
#print axioms phi_envelope

end Kirchhoff.Gevrey.Scale
