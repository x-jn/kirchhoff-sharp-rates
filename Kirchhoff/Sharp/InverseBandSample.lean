module

public import Kirchhoff.Sharp.InverseBandCutoff

@[expose] public section

/-!
# The sampled spectral envelope also gives a sharp cutoff

Real-frequency windows allow neighboring integer samples. A fixed
logarithmic floor on the samples is absorbed using only the lower
step bound and Bernoulli's inequality.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary Gevrey
open scoped Topology

variable {a K : ℝ} {L : Shift} {φ : ℝ → ℝ}

private theorem step_lower (ha : 1 < a) (hg : 1 < a * L.d) (j : ℕ) :
    (a * L.d)^j ≤ a^j * L.w j := by
  have ha' := one_pos.trans ha
  induction j with
  | zero => simp [L.initial]
  | succ j ih =>
    rw [pow_succ (a*L.d)]
    apply (mul_le_mul_of_nonneg_right ih (one_pos.trans hg).le).trans
    rw [pow_succ]
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_left (L.step j) (by positivity : 0 ≤ a^j * a))

private theorem log_window (ha : 1 < a) (hg : 1 < a * L.d) (hK : 0 ≤ K) :
    ∃ C > 0, ∀ (j : ℕ) (y : ℝ), 0 < y → y ≤ (2*a) * a^j →
      1 + K * log y ≤ C * (a^j * L.w j) := by
  have ha' := one_pos.trans ha
  have hd := sub_pos.mpr hg
  have hl := log_pos ha
  have hu : 0 < log (2*a) := log_pos (by linarith only [ha])
  refine ⟨1 + K * (log (2*a) + log a / (a*L.d-1)), by positivity,?_⟩
  intro j y hy hy'
  have hw := step_lower ha hg j
  have hw' := (one_le_pow₀ hg.le).trans hw
  have hb := one_add_mul_le_pow (show -2 ≤ a*L.d-1 from by linarith only [hg]) j
  rw [show 1+(a*L.d-1) = a*L.d by ring] at hb
  have hj : (j:ℝ) ≤ a^j * L.w j / (a*L.d-1) := by
    rw [le_div_iff₀ hd]
    linarith only [hb,hw]
  have h₁ := log_le_log hy hy'
  rw [log_mul (by positivity) (by positivity), log_pow] at h₁
  have h₂ : log y ≤ (log (2*a) + log a / (a*L.d-1)) * (a^j * L.w j) := by
    apply h₁.trans
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right hu.le hw')
      ((mul_le_mul_of_nonneg_right hj hl.le).trans_eq (by ring))
  rw [add_mul, one_mul, mul_assoc K]
  exact add_le_add hw' (mul_le_mul_of_nonneg_left h₂ hK)

theorem Window.sampled_cost (hw : Window a L φ) (ha : 1 < a)
    (hg : 1 < a * L.d) (hK : 0 ≤ K) :
    Comparable atTop (costEnvelope φ K) (fun x => x * lowerWeight φ x) := by
  have ha' := one_pos.trans ha
  have hp := hw.lowerWeight_pos ha hg.le one_pos
  have hm := (hw.lowerWeight_mono ha hg.le).mono (Ici_subset_Ioi.mpr one_pos)
  have hm' := (spectral_cost_mono hp hm).2
  rw [max_eq_left one_pos.le] at hm'
  obtain ⟨m,hm₀,_,_,hl⟩ := hw.minorant ha hg.le 1 one_pos a ha'
  obtain ⟨_,_,P,hP,hu⟩ := hw 1 one_pos (2*a) (by positivity)
  obtain ⟨Q,hQ,hlog⟩ := log_window ha hg hK
  let R := max P Q
  have hR : 0 < R := hP.trans_le (le_max_left ..)
  refine ⟨1, one_pos, 2 * (R/m), by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have hx' := one_pos.trans_le hx
  constructor
  · rw [one_mul]
    apply costEnvelope_greatest hm' _ hx
    intro n hn
    have hn' := one_pos.trans_le hn
    exact mul_le_mul_of_nonneg_left
      ((hw.lowerWeight_le ha hg.le hn').trans (le_max_left ..)) hn'.le
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near hx ha
  let n := ⌊x⌋₊
  have hn : x ≤ freq n := (Nat.lt_floor_add_one x).le
  have hn' : freq n ≤ 2*x := by
    unfold freq n
    linarith only [hx, Nat.floor_le hx'.le]
  have hn₀ := hx'.trans_le hn
  have hx₁ : 1 * a^j ≤ x := by simpa only [one_mul] using hj
  have hx₂ : x ≤ a * a^j := by simpa only [pow_succ'] using hj'.le
  have hn₂ : freq n ≤ (2*a) * a^j := by
    rw [mul_assoc]
    exact hn'.trans (mul_le_mul_of_nonneg_left hx₂ zero_le_two)
  have hb : flooredWeight φ K (freq n) ≤ R * (a^j * L.w j) := by
    have hs := (mul_pos (pow_pos ha' j) (L.positive j)).le
    exact max_le ((hu _ _ (hx₁.trans hn) hn₂).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) hs))
      ((hlog j _ hn₀ hn₂).trans (mul_le_mul_of_nonneg_right (le_max_right ..) hs))
  apply (costEnvelope_le φ hK hn).trans
  calc
    _ ≤ 2*x * (R * (a^j * L.w j)) := mul_le_mul_of_nonneg_left hb hn₀.le |>.trans
      (mul_le_mul_of_nonneg_right hn' (mul_pos hR (mul_pos (pow_pos ha' _) (L.positive _))).le)
    _ = 2 * (R/m) * (x * (m * (a^j * L.w j))) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hl _ _ hx₁ hx₂).1 hx'.le)
      (by positivity)

theorem Bands.inverse_sampled_cost {T z : ℝ} {d : ℕ → ℝ} {i : ℝ → ℕ}
    {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}
    (h : Bands a L.w T u d i) (ha : 1 < a) (hg : 1 < a * L.d) (hw : Window a L φ)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (hz : 0 < z) (hK : 0 ≤ K) :
    let N := fun t => costInverse (costEnvelope φ K) 0 (I T u (T-t) / z)
    Comparable (𝓝[<] T) (M u) N ∧
    ∀ σ > 0, Comparable (𝓝[<] T) (Z σ u) (fun t => (N t)^(4*σ)) := by
  have hi := h.integral_cost ha hg.le (hw.minorant ha hg.le) hu hT
  have hx := (hi.inverse_cost (h.mass_limit ha hT) (hw.lowerWeight_pos ha hg.le one_pos)
    ((hw.lowerWeight_mono ha hg.le).mono (Ici_subset_Ioi.mpr one_pos))
    (costEnvelope_tendsto φ hK) ((costEnvelope_mono φ hK).monotoneOn (Ici 0))
    (hw.sampled_cost ha hg hK) hz).symm
  have hp := hx.symm.pos ((h.mass_limit ha hT).eventually (eventually_gt_atTop 0))
  exact ⟨hx,fun _ hσ => (h.moment_at_mass ha hT hσ).trans (hx.rpow hp _)⟩

#print axioms Window.sampled_cost
#print axioms Bands.inverse_sampled_cost

end Kirchhoff.Sharp
