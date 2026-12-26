module

public import Kirchhoff.Sharp.DilationInverse
public import Kirchhoff.Sharp.AsymptoticPeaks

@[expose] public section

/-!
# Universal bounds in terms of the generalized inverse

Only eventual monotonicity and the upper dilation condition enter.
The integral estimate is eventual. The norm estimate is frequent, so
it implies a positive upper limit on the normalized scale.
-/

noncomputable section
namespace Kirchhoff.Sharp.Dilation.Upper

open Filter Set Necessary MeasureTheory
open scoped Topology

variable {φ : ℝ → ℝ} {b D X T r : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}
  (H : Upper φ b D X)
include H

/-- Uniform comparison between the continuous clock and its local scale. -/
theorem tail :
    ∃ C > 0, ∀ x ≥ X, IntegrableOn (fun y => φ y / y^2) (Ioi x) ∧
      φ x / x ≤ continuousTail φ x ∧ continuousTail φ x ≤ C * (φ x / x) := by
  have hb := zero_lt_one.trans H.base
  have hD := H.pos
  have hq := (div_lt_one hb).mpr H.gap
  have hq₀ := div_pos hD hb
  have hb' := sub_pos.mpr H.base
  have hq' := sub_pos.mpr hq
  refine ⟨(b-1)*(1-D/b)⁻¹,by positivity,?_⟩
  intro x hx
  have hx₀ := H.start.trans_le hx
  have hφ := H.positive hx
  have hsum := (summable_geometric_of_lt_one hq₀.le hq).mul_right (φ x / x)
  have h₀ (k : ℕ) : 0 ≤ φ (b^k*x) / (b^k*x) := by
    have hk := H.positive (hx.trans (le_mul_of_one_le_left hx₀.le
      (one_le_pow₀ (n := k) H.base.le)))
    positivity
  have hk (k : ℕ) : φ (b^k*x) / (b^k*x) ≤ (D/b)^k * (φ x / x) := by
    apply (div_le_div_of_nonneg_right (H.power hx k) (by positivity : 0 ≤ b^k*x)).trans_eq
    rw [div_pow, div_mul_div_comm]
  have hs := Summable.of_nonneg_of_le h₀ hk hsum
  obtain ⟨hi,_,hu⟩ := continuousTail_bounds hs H.base H.initial H.mono hx₀ hx
  refine ⟨hi,continuousTail_lower H.initial H.mono hx₀ hx hi,?_⟩
  have he := hs.tsum_le_tsum hk hsum
  rw [tsum_mul_right,tsum_geometric_of_lt_one hq₀.le hq] at he
  rw [mul_assoc]
  exact hu.trans (mul_le_mul_of_nonneg_left he hb'.le)

theorem necessary_integral (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hr : 0 < r) (hw : Data φ r u₀ u₁) (hb : unbounded T u) :
    ∃ c > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), c * (h * inverse φ h ^ 2) < I T u h := by
  let K := (1-1/2) * r / (doubledEnergy u 0+1)
  have hE : 0 < doubledEnergy u 0 := (valid hu hT).E_pos hb
  have hK : 0 < K := by unfold K; exact div_pos (mul_pos (by norm_num) hr) (by positivity)
  obtain ⟨A,hA,hsep⟩ := H.separation (half_pos hK)
  have hA₀ := zero_lt_one.trans_le hA
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp
    (geometric_clock hu hT hr hw hb H.initial H.mono one_lt_two).2
  refine ⟨(r/4)/(K*A^2),by positivity,?_⟩
  filter_upwards [H.diverges.eventually (eventually_ge_atTop (max X N₀*A)),
    H.crossing,Ioc_mem_nhdsGT hT] with h hy hc hh
  let N := inverse φ h / A
  have hN : max X N₀ ≤ N := (le_div_iff₀ hA₀).mpr hy
  have hx := (le_max_left X N₀).trans hN
  have hx₀ := H.start.trans_le hx
  have he : A * N = inverse φ h := mul_div_cancel₀ _ hA₀.ne'
  have hsep' := hsep N hx (inverse φ h) he.le
  have hh' : h < K * (φ N / N) := by linarith only [hc.1,hsep']
  obtain ⟨hs,hc'⟩ := hN₀ N ((le_max_right X N₀).trans hN)
  have hl : φ N / N ≤ ∑' j : ℕ, φ (2^j*N)/(2^j*N) := by
    have hpos (j : ℕ) : 0 ≤ φ (2^j*N)/(2^j*N) := by
      have hp := H.positive (hx.trans (le_mul_of_one_le_left hx₀.le
        (one_le_pow₀ (n := j) one_le_two)))
      positivity
    simpa only [pow_zero,one_mul] using hs.le_tsum 0 (fun j _ => hpos j)
  have hI : r/(2*2) * N * φ N < I T u h := by
    by_contra! hi
    exact hh'.not_ge ((mul_le_mul_of_nonneg_left hl hK.le).trans (hc' h hh hi))
  apply lt_trans _ hI
  rw [← he]
  apply (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hh'
    (by positivity : 0 < (A*N)^2)) (by positivity : 0 < (r/4)/(K*A^2))).trans_eq
  field_simp
  ring

theorem necessary_peaks (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hr : 0 < r) (hw : Data φ r u₀ u₁) (hb : unbounded T u) :
    ∃ c > 0, ∃ᶠ h in 𝓝[>] (0:ℝ), h < T ∧ c * inverse φ h < M u (T-h) := by
  have hE : 0 < doubledEnergy u 0 := (valid hu hT).E_pos hb
  let c := r / (doubledEnergy u 0+3)
  have hc : 0 < c := by unfold c; positivity
  have hc₁ : c * (doubledEnergy u 0+1) < r := by
    unfold c
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    linarith
  have hc₂ : 2*c < r := by
    unfold c
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨A,hA,ha⟩ := H.cutoff (inv_pos.mpr hc)
  have hA₀ := zero_lt_one.trans_le hA
  have hy := H.positive (le_max_right 1 X)
  have hy₀ : 0 < max 1 X := by positivity
  have hp := continuous_peaks hu hT hr hw hb H.initial H.mono hc hc₁ hc₂ X
  refine ⟨(2*A)⁻¹,by positivity,?_⟩
  refine (hp.and_eventually (eventually_mem_set.mpr
    (Ioo_mem_nhdsGT (div_pos hy hy₀)))).mono ?_
  rintro h ⟨⟨ht,hm,hi,_,hl⟩,hh⟩
  have hm₀ := H.start.trans hm
  have hq := continuousTail_lower H.initial H.mono hm₀ hm.le hi
  have hne : (levelSet φ h).Nonempty := ⟨_,le_max_left 1 X,hh.2.le⟩
  have hx := ha _ hm.le h (hq.trans ((le_inv_mul_iff₀ hc).mpr hl.le))
  have hv : inverse φ h ≤ A * M u (T-h) := csSup_le hne hx
  refine ⟨ht,(inv_mul_lt_iff₀ (by positivity : 0 < 2*A)).mpr ?_⟩
  exact hv.trans_lt (mul_lt_mul_of_pos_right (by linarith) hm₀)

#print axioms tail
#print axioms necessary_integral
#print axioms necessary_peaks

end Kirchhoff.Sharp.Dilation.Upper
