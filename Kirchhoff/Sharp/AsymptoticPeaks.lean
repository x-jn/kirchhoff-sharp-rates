module

public import Kirchhoff.Sharp.AsymptoticTail

@[expose] public section

/-!
# A necessary clock at the instantaneous physical norm

Passing from geometric peak windows to the integral of the spectral weight
keeps the coefficient in front of the clock explicit, even when inversion
of that clock would magnify bounded factors.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter MeasureTheory Necessary
open scoped Topology

variable {T r x₀ : ℝ} {φ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

/-- A limsup bound in physical frequency. The clock is evaluated at the
instantaneous norm, which can exceed any prescribed level at the reported
times. The spectral tail is a genuine positive integral there. -/
theorem continuous_peaks (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hr : 0 < r) (hw : Data φ r u₀ u₁) (hb : unbounded T u)
    (hp : 0 < φ x₀) (hm : MonotoneOn φ (Ici x₀))
    {c : ℝ} (hc : 0 < c) (hc₁ : c * (doubledEnergy u 0 + 1) < r)
    (hc₂ : 2*c < r) (L : ℝ) :
    ∃ᶠ h in 𝓝[>] (0:ℝ), h < T ∧ L < M u (T-h) ∧
      IntegrableOn (fun y => φ y / y^2) (Ioi (M u (T-h))) ∧
      0 < continuousTail φ (M u (T-h)) ∧ c * continuousTail φ (M u (T-h)) < h := by
  have hE : 0 < doubledEnergy u 0 := (valid hu hT).E_pos hb
  have he : 0 < doubledEnergy u 0 + 1 := by positivity
  have hmax := lt_min ((one_lt_div (by positivity : 0 < c * (doubledEnergy u 0 + 1))).mpr hc₁)
    ((one_lt_div (by positivity : 0 < 2*c)).mpr hc₂)
  obtain ⟨a, ha, ha'⟩ := exists_between hmax
  have ha₀ := zero_lt_one.trans ha
  have hk := sub_pos.mpr ha
  obtain ⟨ha₁,ha₂⟩ := lt_min_iff.mp ha'
  have h₁ : c * (a-1) < (1-1/a)*r/(doubledEnergy u 0+1) := by
    have h := (lt_div_iff₀ (by positivity : 0 < c*(doubledEnergy u 0+1))).mp ha₁
    rw [show 1-1/a = (a-1)/a by field_simp]
    field_simp
    linarith only [h]
  have h₂ : c * (a-1) * (1:ℝ)^2 < r/(2*a)*(a-1) := by
    have h := (lt_div_iff₀ (by positivity : 0 < 2*c)).mp ha₂
    rw [one_pow, mul_one]
    exact mul_lt_mul_of_pos_right ((lt_div_iff₀ (by positivity)).mpr
      (by linarith only [h])) hk
  obtain ⟨hs, hj⟩ := geometric_peaks hu hT hr hw hb hp hm ha (mul_pos hc hk) h₁ one_pos h₂
  have ht := tendsto_pow_atTop_atTop_of_one_lt ha
  have hτ := (gridTail_tendsto φ a).const_mul (c*(a-1))
  rw [mul_zero] at hτ
  rw [frequently_iff_forall_eventually_exists_and]
  intro P hP
  obtain ⟨ε,hε,hε'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hP
  obtain ⟨n,⟨h,hh,hl,hu',hM⟩,hn,hn',hsmall⟩ :=
    (hj.and_eventually ((ht.eventually (eventually_ge_atTop x₀)).and
      ((ht.eventually (eventually_ge_atTop L)).and (hτ.eventually_lt_const hε)))).exists
  rw [one_mul] at hM
  obtain ⟨hi,_,hf⟩ := continuousTail_grid hs ha hp hm hn
  obtain ⟨hj',hpos,hmono⟩ := continuousTail_restrict hp hm (pow_pos ha₀ n) hn hM.le hi
  refine ⟨h, ⟨hh.2,hn'.trans_lt hM,hj',hpos,?_⟩, hε' ⟨hh.1,hu'.trans hsmall⟩⟩
  apply (mul_le_mul_of_nonneg_left (hmono.trans hf) hc.le).trans_lt
  rwa [← mul_assoc]

#print axioms continuous_peaks

end Kirchhoff.Sharp

