module

public import Kirchhoff.Sharp.AsymptoticSmooth
public import Kirchhoff.Sharp.NecessaryClock
public import Kirchhoff.Sharp.Threshold
public import Kirchhoff.Sharp.Integral

@[expose] public section

/-!
# Necessary growth with no spectral assumption on the initial data

Smooth boundary compatibility gives every logarithmic radius. Applied
at the cutoff log(1/h)/h, the geometric clock rules out every bounded
subsequence of the normalized integral. This implies arbitrarily large
peaks for the instantaneous norm after the corresponding normalization.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {T : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

theorem smooth_log_data (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (r : ℝ) :
    Data Real.log r u₀ u₁ := by
  apply (data_iff_initial hu ⟨le_rfl,hT⟩ Real.log r).mp
  refine (smooth_moment hu ⟨le_rfl,hT⟩ (2*r)).congr fun n => ?_
  change freq n ^ (2*r) * (coeff (velocity u 0) n ^ 2 + freq n ^ 2 * coeff (u 0) n ^ 2) = _
  rw [Real.rpow_def_of_pos (freq_pos n), mul_comm (log _), add_comm]

private theorem smooth_integral_bound (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hb : unbounded T u) (B : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), B * profileTime 1 2 h ≤ I T u h := by
  let E := doubledEnergy u 0 + 1
  have hE : 0 < E := add_pos ((valid hu hT).E_pos hb) one_pos
  obtain ⟨r,hr⟩ := exists_gt (max (4*B) (2*E))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hr
  have hr' := (mul_pos (by norm_num : (0:ℝ) < 2) hE).trans h₂
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hm : MonotoneOn Real.log (Ici 2) :=
    fun _ hx _ _ hl => Real.log_le_log (lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) hx) hl
  have hclock := (geometric_clock hu hT hr' (smooth_log_data hu hT r) hb hp hm
    (by norm_num : (1:ℝ) < 2)).2
  have hN := profileTime_tendsto (p := 1) one_pos 1
  filter_upwards [Ioo_mem_nhdsGT hT, log_inv_tendsto.eventually (eventually_ge_atTop 1),
    hN.eventually hclock] with h ht hl hz
  let N := profileTime 1 1 h
  have hh := ht.1
  have he : N = (1/h) * log (1/h) := by
    rw [show N = profileTime 1 1 h from rfl, profileTime, Real.rpow_neg_one,
      Real.rpow_one, one_div]
  have hL := zero_lt_one.trans_le hl
  have hle : 1/h ≤ N := he.symm ▸ le_mul_of_one_le_right (one_div_pos.mpr hh).le hl
  have hn := (one_div_pos.mpr hh).trans_le hle
  have hlog := Real.log_le_log (one_div_pos.mpr hh) hle
  have hlog' := hL.trans_le hlog
  have hmul : profileTime 1 2 h = N * log (1/h) := by
    rw [he, profileTime, Real.rpow_neg_one, Real.rpow_two, one_div]
    ring
  rw [hmul]
  apply le_trans _ (show r/(2*2) * N * log N ≤ I T u h from ?_)
  · rw [← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [h₁] : B ≤ r/(2*2)) hn.le)
      hlog hL.le (by positivity)
  by_contra! hi
  have hsmall := hz.2 h ⟨hh,ht.2.le⟩ hi.le
  have hu (j : ℕ) : 0 ≤ log (2^j*N)/(2^j*N) := by
    have hle' := le_mul_of_one_le_left hn.le
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j))
    exact div_nonneg (hlog'.le.trans (Real.log_le_log hn hle')) (by positivity)
  have hg := hz.1.le_tsum 0 (fun j _ => hu j)
  rw [pow_zero, one_mul] at hg
  have hx : h ≤ log N / N := by
    apply (le_div_iff₀ hn).mpr
    exact le_trans (le_of_eq (by rw [he]; field_simp)) hlog
  have hy : 1 < (1-1/2)*r/E := (one_lt_div hE).mpr (by linarith only [h₂])
  exact (lt_mul_of_one_lt_left hh hy).not_ge
    ((mul_le_mul_of_nonneg_left (hx.trans hg) (zero_le_one.trans hy.le)).trans hsmall)

/-- The integral bound holds eventually at every fixed level. The
instantaneous bound is frequent, with no assertion about its liminf. -/
theorem smooth_growth (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hb : unbounded T u) :
    Tendsto (fun h => h * I T u h / (log (1/h))^2) (𝓝[>] (0:ℝ)) atTop ∧
      ∀ B : ℝ, ∃ᶠ h in 𝓝[>] (0:ℝ), B < h * M u (T-h) / log (1/h) := by
  constructor
  · apply tendsto_atTop.mpr
    intro B
    filter_upwards [smooth_integral_bound hu hT hb B, Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)]
      with h hi hh
    have hh' := hh.1
    have hl := Real.log_pos ((one_lt_div hh').mpr hh.2)
    rw [le_div_iff₀ (by positivity)]
    rw [profileTime, Real.rpow_neg_one, Real.rpow_two] at hi
    exact le_trans (le_of_eq (by field_simp)) (mul_le_mul_of_nonneg_left hi hh'.le)
  · intro B
    have hB : B < √(1 * (B^2+1)) := (le_abs_self B).trans_lt (by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith))
    have hf := mass_frequent (q := 2) (valid hu hT) one_pos (by positivity : 0 < B^2+1)
      (fun c _ => smooth_integral_bound hu hT hb c) B hB
    refine (hf.and_eventually (eventually_mem_set.mpr
      (Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)))).mono fun h hx => ?_
    obtain ⟨hm,hh,hh'⟩ := hx
    have hl := Real.log_pos ((one_lt_div hh).mpr hh')
    rw [lt_div_iff₀ hl]
    rw [show ((1:ℝ)+1)/2 = 1 by norm_num, show (2:ℝ)/2 = 1 by norm_num, profileTime,
      Real.rpow_neg_one, Real.rpow_one] at hm
    exact lt_of_eq_of_lt (by field_simp) (mul_lt_mul_of_pos_left hm hh)

#print axioms smooth_log_data
#print axioms smooth_growth

end Kirchhoff.Sharp
