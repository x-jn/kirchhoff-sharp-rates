module

public import Kirchhoff.Sharp.ScheduleIterScale
public import Kirchhoff.Sharp.Window
public import Kirchhoff.Gevrey.ShiftCompare

@[expose] public section

/-!
# Physical windows at every finite logarithmic depth

The fixed physical dilations are allowed to depend on all earlier
construction choices. No lower cutoff on the frequencies is required.
-/

noncomputable section
namespace Kirchhoff.Sharp.Schedule

open Real Gevrey

variable {L q a U V x D : ℝ} {j n : ℕ} {S : Shift}

private theorem shift_log_upper (hx : 0 < x) :
    log (exp 1 + x) ≤ 2 * logFloor x := by
  have hmax : exp 1 + x ≤ 2 * max (exp 1) x := by
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  apply (Real.log_le_log (by positivity) hmax).trans
  rw [Real.log_mul (by positivity) ((exp_pos _).trans_le (le_max_left _ _)).ne']
  change log 2 + logFloor x ≤ _
  linarith only [Real.log_le_sub_one_of_pos zero_lt_two, one_le_logFloor x]

private theorem log_floor_window (ha : 1 < a) (hL : 0 < L)
    (hV : 0 < V) (hU : 0 < U) (hl : V * a^j ≤ x) (hu : x ≤ U * a^j) :
    L+j ≤ (2 * (L + (1+|log V|)/log a)) * logFloor x ∧
    logFloor x ≤ (1 + (log (exp 1 + U) / L + log a)) * (L+j) := by
  have hx := (mul_pos hV (pow_pos (zero_lt_one.trans ha) j)).trans_le hl
  have hlog := Real.log_pos ha
  obtain ⟨h₁,h₂⟩ := Scale.log_compare ha hL hV hU hl hu
  constructor
  · apply h₁.trans
    rw [mul_comm 2, mul_assoc _ 2]
    exact mul_le_mul_of_nonneg_left (shift_log_upper hx) (by positivity)
  · rw [add_mul, one_mul]
    have hmax : max (exp 1) x ≤ exp 1 + x :=
      max_le (le_add_of_nonneg_right hx.le) (le_add_of_nonneg_left (exp_pos _).le)
    apply (Real.log_le_log ((exp_pos _).trans_le (le_max_left _ _)) hmax).trans
    exact h₂.trans (le_add_of_nonneg_left (by positivity))

theorem iter_weight_compare (ha : 1 < a) (hL : 1 ≤ L) (hq : 1 ≤ q) (n : ℕ)
    (hV : 0 < V) (hU : 0 < U) :
    ∃ c > 0, ∃ C > 0, ∀ (j : ℕ) (x : ℝ), V * a^j ≤ x → x ≤ U * a^j →
      c * (a^j * iterWait L q n j) ≤ iterWeight q n x ∧
      iterWeight q n x ≤ C * (a^j * iterWait L q n j) := by
  let F := 2 * (L + (1+|log V|)/log a)
  let G := 1 + (log (exp 1+U) / L + log a)
  have ha₀ := zero_lt_one.trans ha
  have hL₀ := zero_lt_one.trans_le hL
  have hlog := Real.log_pos ha
  have hp : 0 < log (exp 1 + U) :=
    Real.log_pos ((Real.one_lt_exp_iff.mpr zero_lt_one).trans (lt_add_of_pos_right _ hU))
  have hF : 1 ≤ F := by
    unfold F
    linarith only [hL, show 0 ≤ (1+|log V|)/log a by positivity]
  have hG : 1 ≤ G := le_add_of_nonneg_right (by positivity)
  have hf := zero_lt_one.trans_le hF
  have hg := zero_lt_one.trans_le hG
  refine ⟨V / G^(q+n), by positivity, U * F^(q+n), by positivity, ?_⟩
  intro j x hl hu
  have hy : 0 < L+j := by positivity
  have hY := iterFactor_pos hy q n
  have hX := iterFactor_pos (logFloor_pos x) q n
  have hZ := logFloor_pos x
  obtain ⟨hl',hu'⟩ := log_floor_window ha hL₀ hV hU hl hu
  have h₁ := iter_den_scale hq n hF hZ hy hl'
  have h₂ := iter_den_scale hq n hG hy hZ hu'
  have h₃ : (F^(q+n))⁻¹ * ((L+j) * iterFactor q n (L+j)) ≤
      logFloor x * iterFactor q n (logFloor x) :=
    (inv_mul_le_iff₀ (by positivity : 0 < F^(q+n))).mpr h₁
  unfold iterWeight iterWait
  constructor
  · calc
      _ = V * a^j / (G^(q+n) * ((L+j) * iterFactor q n (L+j))) := by field_simp
      _ ≤ V * a^j / (logFloor x * iterFactor q n (logFloor x)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) h₂
      _ ≤ _ := div_le_div_of_nonneg_right hl (by positivity)
  · calc
      _ ≤ U * a^j / (logFloor x * iterFactor q n (logFloor x)) :=
        div_le_div_of_nonneg_right hu (by positivity)
      _ ≤ U * a^j / ((F^(q+n))⁻¹ * ((L+j) * iterFactor q n (L+j))) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) h₃
      _ = _ := by field_simp

theorem iter_window (ha : 1 < a) (hL : 1 ≤ L) (hq : 1 ≤ q) (hD : 0 < D)
    (hw : ∀ j, S.w j = D * iterWait L q n j) : Window a S (iterWeight q n) := by
  intro V hV U hU
  obtain ⟨c, hc, C, hC, h⟩ := iter_weight_compare ha hL hq n hV hU
  refine ⟨c / D, by positivity, C / D, by positivity, ?_⟩
  intro j x hl hu
  have he (v : ℝ) : v / D * (a^j * S.w j) = v * (a^j * iterWait L q n j) := by
    rw [hw, mul_left_comm (a^j), ← mul_assoc, div_mul_cancel₀ _ hD.ne']
  rw [he, he]
  exact h j x hl hu

end Kirchhoff.Sharp.Schedule

