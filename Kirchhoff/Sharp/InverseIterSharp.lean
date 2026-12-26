module

public import Kirchhoff.Sharp.InverseIterNormalization
public import Kirchhoff.Sharp.AsymptoticInverseClock

@[expose] public section

/-!
# Explicit radius-dependent lower bounds at every logarithmic depth

For each strictly smaller constant the integral estimate holds for all
sufficiently small positive remaining times, and the instantaneous
estimate holds arbitrarily close to zero. At depth zero the integral
estimate retains the extra power of two.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {q r c T : ℝ} {n : ℕ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

private theorem continuous_floor : Continuous logFloor :=
  (continuous_const.max continuous_id).log (fun _ => ((exp_pos 1).trans_le (le_max_left _ _)).ne')

private theorem factor_continuous {x : ℝ} (hx : 0 < x) (q : ℝ) (n : ℕ) :
    ContinuousAt (iterFactor q n) x := by
  induction n generalizing x with
  | zero =>
    change ContinuousAt (fun y : ℝ => y^(q-1)) x
    exact continuousAt_id.rpow_const (Or.inl hx.ne')
  | succ n ih =>
    change ContinuousAt (fun y => logFloor y * iterFactor q n (logFloor y)) x
    exact continuous_floor.continuousAt.mul
      ((ih (logFloor_pos x)).comp continuous_floor.continuousAt)

theorem iterWeight_continuous (q : ℝ) (n : ℕ) : Continuous (iterWeight q n) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact continuousAt_id.div (continuous_floor.continuousAt.mul
    ((factor_continuous (logFloor_pos x) q n).comp continuous_floor.continuousAt))
    (mul_pos (logFloor_pos x) (iterFactor_pos (logFloor_pos x) q n)).ne'

private theorem spend_constant {E D : ℝ} (hE : 0 < E) (hD : 0 < D) (hc : 0 < c)
    (hc' : c * E < 4*r*D) : ∃ z > 0, z < 4*r ∧ c*E < z*D := by
  obtain ⟨z,hz,hz'⟩ := exists_between ((div_lt_iff₀ hD).mpr hc')
  exact ⟨z,(div_pos (mul_pos hc hE) hD).trans hz,hz',(div_lt_iff₀ hD).mp hz⟩

theorem iter_radius_peaks_of_estimates {E : ℝ} (hv : (Flow.physical T u).Valid T)
    (hE : 0 < E) (hest : ∀ z > 0, z < 4*r →
      CostEstimate (fun x => x * iterWeight q n x) z E T u)
    (hq : 1 < q) (hc : 0 < c) (hc' : c * E < 4*r * (2/(q-1))) (B : ℝ) :
    ∃ᶠ h in 𝓝[>] (0:ℝ), h < T ∧ B < M u (T-h) ∧
      c < h * (log^[n+1] (M u (T-h)))^(q-1) := by
  have hd := sub_pos.mpr hq
  obtain ⟨z,hz,hz',hcz⟩ := spend_constant (D := 2/(q-1)) hE (by positivity) hc hc'
  let A := √E
  have hA : 0 < A := Real.sqrt_pos.mpr hE
  have hκ := div_pos hz hE
  have hκ₁ : z/E * E < 4*r := (div_mul_cancel₀ z hE.ne').trans_lt hz'
  have hκ₂ : z/E * A^2 < 4*r := by rw [show A^2 = E from Real.sq_sqrt hE.le]; exact hκ₁
  have hκ₃ : c < z/E * (2/(q-1)) := by
    rw [div_mul_eq_mul_div]
    exact (lt_div_iff₀ hE).mpr hcz
  have ht := (iterWeight_adjusted_limit (n := n) (X := fun x => A*x) hq one_pos
    (iterLog_ratio_mul hA n)).const_mul (z/E)
  rw [Real.one_rpow, mul_one] at ht
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually_const_lt hκ₃)
  obtain ⟨x₀,hx,hm⟩ := iterWeight_mono q n
  apply (effectiveTail_peaks_of_estimates hv hE hest (iterWeight_pos hx q n) hm
    hκ hκ₁ hA hκ₂
    (max N (max 0 (max B (tower (n+1)) / A)))).mono
  rintro h ⟨hh,hM,_,_,hl⟩
  obtain ⟨hM₀,hM₁⟩ := max_lt_iff.mp hM
  obtain ⟨hM₂,hM₃⟩ := max_lt_iff.mp hM₁
  rw [div_lt_div_iff_of_pos_right hA] at hM₃
  obtain ⟨hB,hL⟩ := max_lt_iff.mp hM₃
  have hd' := hN _ hM₀.le
  rw [costTail_spectral _ hM₂, mul_div_cancel₀ _ hA.ne', ← mul_assoc] at hd'
  exact ⟨hh,hB,hd'.trans (mul_lt_mul_of_pos_right hl
    (Real.rpow_pos_of_pos (one_pos.trans (iter_log_one_lt hL)) _))⟩

theorem iter_radius_peaks (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hw : Data (iterWeight q n) r u₀ u₁) (hb : unbounded T u)
    (hq : 1 < q) (hc : 0 < c) (hc' : c * doubledEnergy u 0 < 4*r * (2/(q-1))) (B : ℝ) :
    ∃ᶠ h in 𝓝[>] (0:ℝ), h < T ∧ B < M u (T-h) ∧
      c < h * (log^[n+1] (M u (T-h)))^(q-1) := by
  obtain ⟨x₀,hx,hm⟩ := iterWeight_mono q n
  exact iter_radius_peaks_of_estimates (valid hu hT) ((valid hu hT).E_pos hb)
    (spectral_cost_estimates hu hT hw hb (iterWeight_pos hx q n) hm) hq hc hc' B

theorem iter_radius_integral_of_clock {E x₀ : ℝ} (hE : 0 < E)
    (hg : Tendsto (fun x => x * iterWeight q n x) atTop atTop)
    (hm' : MonotoneOn (fun x => x * iterWeight q n x) (Ici x₀))
    (hclock : ∀ z > 0, z < 4*r → InverseClock (fun x => x * iterWeight q n x) x₀ z E T u)
    (hq : 1 < q) (hc : 0 < c)
    (hc' : c * E < 4*r * (2/(q-1) * (iterSlope n)^(q-1))) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), c < h * (log^[n+1] (I T u h))^(q-1) := by
  have hd := sub_pos.mpr hq
  have hs := iterSlope_pos n
  obtain ⟨z,hz,hz',hcz⟩ := spend_constant (D := 2/(q-1) * (iterSlope n)^(q-1)) hE (by positivity) hc hc'
  let G (x : ℝ) := x * iterWeight q n x
  have hcon : Continuous G := continuous_id.mul (iterWeight_continuous q n)
  obtain ⟨ht,_,_,he⟩ := (hclock z hz hz').of_continuous
    hg hm' hcon.continuousOn hz
  have hlim := (iterWeight_adjusted_limit (n := n) (X := fun x => z * G x) hq hs
    (iterLog_ratio_cost hq hz n)).const_mul z
  have ht' : Tendsto (fun x => z * G x) atTop atTop := hg.const_mul_atTop hz
  filter_upwards [he, ht.eventually (hlim.eventually_const_lt hcz),
    ht.eventually (ht'.eventually (eventually_gt_atTop (tower (n+1))))] with h hh hl hpos
  rw [hh.1]
  apply lt_of_mul_lt_mul_right _ hE.le
  rw [← mul_assoc] at hl
  apply hl.trans_le
  apply le_trans (mul_le_mul_of_nonneg_right hh.2.2.2.2
    (Real.rpow_pos_of_pos (one_pos.trans (iter_log_one_lt hpos)) _).le)
  exact le_of_eq (mul_rotate _ _ _)

theorem iter_radius_integral (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hw : Data (iterWeight q n) r u₀ u₁) (hb : unbounded T u)
    (hq : 1 < q) (hc : 0 < c)
    (hc' : c * doubledEnergy u 0 < 4*r * (2/(q-1) * (iterSlope n)^(q-1))) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), c < h * (log^[n+1] (I T u h))^(q-1) := by
  obtain ⟨x₀,hx,hm⟩ := iterWeight_mono q n
  have hp := iterWeight_pos hx q n
  obtain ⟨hg,hm'⟩ := spectral_cost_mono hp hm
  exact iter_radius_integral_of_clock ((valid hu hT).E_pos hb) hg hm'
    (fun _ hz hz' => generalized_clock hu hT hw hb hg hm' (spectral_cost_admissible hp hm) hz hz')
    hq hc hc'

#print axioms iter_radius_peaks
#print axioms iter_radius_integral

end Kirchhoff.Sharp
