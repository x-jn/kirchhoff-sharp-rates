module

public import Kirchhoff.Sharp.Schedule
public import Kirchhoff.Sharp.InverseDoubleTail
public import Kirchhoff.Gevrey.ShiftCompare

@[expose] public section

/-!
# An iterated logarithmic spectral weight on physical frequency windows

Both logarithms are positive down to the first Dirichlet frequency.
The comparison is uniform on every fixed dilation window.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real

/-- The first iterated logarithmic correction to the analytic weight. -/
def doubleWeight (q x : ℝ) :=
  x / (log (exp 1 + x) * log (log (exp (exp 1) + x)) ^ q)

namespace Schedule

variable {a L U V x : ℝ} {j : ℕ}

private theorem log_scale {X Y C : ℝ} (hX : 0 < X) (hY : exp 1 ≤ Y)
    (hC : 0 < C) (h : X ≤ C * Y) :
    log X ≤ (1 + |log C|) * log Y := by
  have hY₀ := (Real.exp_pos _).trans_le hY
  have hy : 1 ≤ log Y := by simpa only [Real.log_exp] using Real.log_le_log (exp_pos _) hY
  apply (Real.log_le_log hX h).trans
  rw [Real.log_mul hC.ne' hY₀.ne', add_mul, one_mul, add_comm (log C)]
  exact add_le_add le_rfl ((le_abs_self _).trans
    (le_mul_of_one_le_right (abs_nonneg _) hy))

private theorem loglog_window (ha : 1 < a) (hL : exp 1 ≤ L) (hV : 0 < V)
    (hU : 0 < U) (hl : V * a^j ≤ x) (hu : x ≤ U * a^j) :
    log (L+j) ≤ (1 + |log (L + (1+|log V|)/log a)|) *
      log (log (exp (exp 1) + x)) ∧
    log (log (exp (exp 1) + x)) ≤
      (1 + |log (log (exp (exp 1) + U) / L + log a)|) * log (L+j) := by
  have ha₀ := zero_lt_one.trans ha
  have hA := Real.log_pos ha
  have hL₀ := (exp_pos _).trans_le hL
  have hY := hL.trans (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) j))
  have hx := (mul_pos hV (pow_pos ha₀ j)).trans_le hl
  have hZ : exp 1 ≤ log (exp (exp 1) + x) := by
    simpa only [Real.log_exp] using
      Real.log_le_log (exp_pos (exp 1)) (le_add_of_nonneg_right hx.le)
  have hU' : 0 < log (exp (exp 1) + U) :=
    Real.log_pos ((Real.one_lt_exp_iff.mpr (exp_pos 1)).trans (lt_add_of_pos_right _ hU))
  constructor
  · refine log_scale (by positivity) hZ (by positivity) ?_
    apply (Gevrey.Scale.log_compare ha hL₀ hV hU hl hu).1.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.log_le_log (by positivity)
      (add_le_add (Real.exp_le_exp.mpr (Real.one_lt_exp_iff.mpr zero_lt_one).le) le_rfl)
  · refine log_scale ((exp_pos _).trans_le hZ) hY (by positivity) ?_
    have h : exp (exp 1) + x ≤ (exp (exp 1) + U) * a^j := by
      rw [add_mul]
      exact add_le_add (le_mul_of_one_le_right (exp_pos _).le (one_le_pow₀ ha.le)) hu
    apply (Real.log_le_log (by positivity) h).trans
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, add_mul, mul_comm (j:ℝ)]
    apply add_le_add
    · rw [mul_add, div_mul_cancel₀ _ hL₀.ne']
      exact le_add_of_nonneg_right (by positivity)
    · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hL₀.le) hA.le

private theorem ratio_window {X Y c C w : ℝ} (hY : 0 < Y) (hc : 0 < c)
    (hC : 0 < C) (hw : 0 < w) (hV : 0 < V) (hU : 0 < U) (hl : V * w ≤ x)
    (hu : x ≤ U * w) (h₁ : c * Y ≤ X) (h₂ : X ≤ C * Y) :
    V / C * (w * (1 / Y)) ≤ x / X ∧ x / X ≤ U / c * (w * (1 / Y)) := by
  have hX := (mul_pos hc hY).trans_le h₁
  constructor
  · calc
      _ = V * w / (C * Y) := by field_simp
      _ ≤ V * w / X := div_le_div_of_nonneg_left (by positivity) hX h₂
      _ ≤ _ := div_le_div_of_nonneg_right hl hX.le
  · calc
      _ ≤ U * w / X := div_le_div_of_nonneg_right hu hX.le
      _ ≤ U * w / (c * Y) := div_le_div_of_nonneg_left (by positivity) (by positivity) h₁
      _ = _ := by field_simp

/-- The normalization of the clock can be made after this comparison. -/
theorem double_weight_compare (ha : 1 < a) (hL : exp 1 ≤ L) (q : ℝ)
    (hV : 0 < V) (hU : 0 < U) :
    ∃ c > 0, ∃ C > 0, ∀ (j : ℕ) (x : ℝ), V * a^j ≤ x → x ≤ U * a^j →
      c * (a^j * doubleWait L q j) ≤ doubleWeight q x ∧
      doubleWeight q x ≤ C * (a^j * doubleWait L q j) := by
  let F := L + (1+|log V|)/log a
  let D := log (exp 1 + U) / L + log a
  let P := log (exp (exp 1) + U) / L + log a
  let m := min (((1+|log F|)⁻¹) ^ q) ((1+|log P|) ^ q)
  let M := max (((1+|log F|)⁻¹) ^ q) ((1+|log P|) ^ q)
  have ha₀ := zero_lt_one.trans ha
  have hA := Real.log_pos ha
  have hL₀ := (exp_pos _).trans_le hL
  have hp : 0 < log (exp 1 + U) :=
    Real.log_pos ((Real.one_lt_exp_iff.mpr zero_lt_one).trans (lt_add_of_pos_right _ hU))
  have hD : 0 < D := by unfold D; positivity
  have hF : 0 < F := by unfold F; positivity
  have hm : 0 < m := by unfold m; positivity
  have hM : 0 < M := by unfold M; positivity
  refine ⟨V / (D*M), by positivity, U / (F⁻¹*m), by positivity, ?_⟩
  intro j x hl hu
  have hy : 1 < L+j := ((Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hL).trans_le
    (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hly := Real.log_pos hy
  obtain ⟨h₁, h₂⟩ := Gevrey.Scale.log_compare ha hL₀ hV hU hl hu
  obtain ⟨h₃, h₄⟩ := loglog_window ha hL hV hU hl hu
  have hs : F⁻¹ * (L+j) ≤ log (exp 1 + x) := (inv_mul_le_iff₀ hF).mpr h₁
  have ht : (1 + |log F|)⁻¹ * log (L+j) ≤ log (log (exp (exp 1) + x)) :=
    (inv_mul_le_iff₀ (by positivity : 0 < 1 + |log F|)).mpr h₃
  have h₅ := power_bounds (by positivity) (by positivity) hly ht h₄ q
  have hc : 0 ≤ F⁻¹ * (L+j) := by positivity
  have hd : 0 ≤ m * log (L+j)^q := by positivity
  unfold doubleWeight doubleWait
  refine ratio_window (by positivity) (by positivity) (by positivity)
    (by positivity) hV hU hl hu ?_ ?_
  · rw [mul_mul_mul_comm]
    exact mul_le_mul hs h₅.1 hd (hc.trans hs)
  · rw [mul_mul_mul_comm D]
    exact mul_le_mul h₂ h₅.2 (hd.trans h₅.1) (by positivity : 0 ≤ D * (L+j))

end Schedule
end Kirchhoff.Sharp

