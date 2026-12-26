module

public import Kirchhoff.Sharp.NecessaryOscillationModes
public import Kirchhoff.Sharp.NecessaryOscillationSplit

@[expose] public section

/-!
# A simultaneous cost and departure estimate on one active mode

For every large cutoff and every sufficiently late observation time,
an amplified mode above the cutoff is reached before a known level
of cumulative mass. The same mode controls the integrated departure
from every admissible reference stiffness.

The estimate requires no positivity, monotonicity or continuity of
the spectral weight.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {X : Flow} {T t s N D r d z : ℝ} {φ : ℝ → ℝ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

private theorem high_before (h : X.Valid T) (hb : X.Unbounded T)
    (ht : t ∈ Ico 0 T) (hD : 0 < D) :
    ∃ s ∈ Ioo t T, D < X.M2 s ∧ X.F s ≤ X.F t + D * (T-t) := by
  let B := X.F t + D * (T-t)
  have hB : X.F t < B := lt_add_of_pos_right _ (mul_pos hD (sub_pos.mpr ht.2))
  obtain ⟨w, hw, hw'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT ht.2)).and
    ((cumulative_diverges h hb).eventually (eventually_gt_atTop B))).exists
  have hc : ContinuousOn X.F (Icc t w) := by
    intro v hv
    exact ((h.F_deriv ⟨ht.1.trans hv.1, hv.2.trans_lt hw.2⟩).mono
      (show Icc t w ⊆ Ici 0 from fun _ hz => ht.1.trans hz.1)).continuousWithinAt
  obtain ⟨u,hu,hu'⟩ := intermediate_value_Ioo hw.1.le hc
    (show B ∈ Ioo (X.F t) (X.F w) from ⟨hB, hw'⟩)
  have htu : u < T := hu.2.trans hw.2
  obtain ⟨v,hv,hv'⟩ := exists_hasDerivAt_eq_slope X.F X.M2 hu.1
    (hc.mono (Icc_subset_Icc_right hu.2.le))
    (fun z hz => (h.F_deriv ⟨ht.1.trans hz.1.le, hz.2.trans htu⟩).hasDerivAt
      (Ici_mem_nhds (ht.1.trans_lt hz.1)))
  refine ⟨v,⟨hv.1,hv.2.trans htu⟩,?_,(h.F_mono
    ⟨ht.1.trans hv.1.le,hv.2.trans htu⟩ ⟨ht.1.trans hu.1.le,htu⟩ hv.2.le).trans_eq hu'⟩
  rw [hv',hu',lt_div_iff₀ (sub_pos.mpr hu.1)]
  unfold B
  rw [add_sub_cancel_left]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right htu _) hD

private theorem cost_of_exponent {x a Q B p : ℝ} (hz : 0 < z) (hz' : z < 2*d)
    (hx : 0 < x) (ha : 0 ≤ a) (hQ : Q ≤ d/z * B) (hp : d * p < Q/x + x*a) :
    z*x*p < B + 2*x^2*a := by
  have hd := (half_pos hz).trans (show z/2 < d by linarith only [hz'])
  have hc : 1 ≤ d/z*2 := by rw [div_mul_eq_mul_div,le_div_iff₀ hz]; linarith only [hz']
  rw [← sub_lt_iff_lt_add,lt_div_iff₀ hx] at hp
  apply (mul_lt_mul_iff_right₀ (div_pos hd hz)).mp
  rw [show d/z * (z*x*p) = d * p * x by field_simp]
  linarith only [hp,hQ,le_mul_of_one_le_left (mul_nonneg (sq_nonneg x) ha) hc]

private theorem cost_of_large_mode (h : X.Valid T)
    (ht : t ∈ Ico 0 T) (hs : s ∈ Ico t T) (hz : 0 < z) (hz' : z < 2*d)
    (hq : (|X.b 0| + |X.b t| + X.F t) / 2 ≤ d/z * X.F t)
    (n : ℕ) (hn : (X.C*X.C) * X.e n 0 * exp (d*φ (freq n)) < X.e n s)
    {L : ℝ} (hL : L ∈ Icc 1 X.C) :
    z * freq n * φ (freq n) < X.F t + 2 * freq n ^ 2 * centerDeparture X L t s := by
  let Q := (|X.b 0| + |X.b t| + X.F t) / 2
  let a := centerDeparture X L t s
  have hC := zero_lt_one.trans_le h.C_ge
  have hb : X.e n t ≤ X.C * X.e n 0 * exp (Q / freq n) := by
    unfold Q
    rw [div_div]
    exact h.sharp_bound n ht
  apply cost_of_exponent hz hz' (freq_pos n) (centerDeparture_nonneg X L hs.1) hq
  by_contra! he
  have h₁ := mul_le_mul hL.2 hb (X.e_nonneg n t) hC.le
  apply hn.not_ge
  calc
    _ ≤ exp (freq n * a) * (L * X.e n t) := centered_integral_compare h hL.1 ht hs n
    _ ≤ exp (freq n * a) * (X.C * (X.C * X.e n 0 * exp (Q / freq n))) :=
      mul_le_mul_of_nonneg_left h₁ (exp_pos _).le
    _ = X.C*X.C * X.e n 0 * exp (Q / freq n + freq n * a) := by rw [exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr he)
      (mul_nonneg (mul_nonneg hC.le hC.le) (X.e_nonneg ..))

theorem DefectBudget.activation_tail (hD : DefectBudget X T D)
    (h : X.Valid T) (hb : X.Unbounded T) (hpos : 0 < D) (hw : TailData X φ d)
    (hz : 0 < z) (hz' : z < 2*d) :
    ∃ N₀ > 0, ∀ᶠ t in 𝓝[<] T, ∀ N ≥ N₀,
      ∃ s ∈ Ioo t T, D*N^2 < X.M2 s ∧ X.F s ≤ X.F t + D * N^2 * (T-t) ∧
        ∃ n, N ≤ freq n ∧ 0 < X.e n 0 ∧
        X.C*X.C * X.e n 0 * exp (d*φ (freq n)) < X.e n s ∧
        z * freq n * φ (freq n) < X.F t + D * N^2 * (T-t) ∧
        ∀ L ∈ Icc 1 X.C,
          z * freq n * φ (freq n) < X.F t + 2 * freq n ^ 2 * centerDeparture X L t s := by
  have hq : ∀ᶠ t in 𝓝[<] T, (|X.b 0| + |X.b t| + X.F t) / 2 ≤ d/z * X.F t := by
    have hlim := (modal_ratio h hb).eventually_lt_const
      (show 1/2 < d/z from (lt_div_iff₀ hz).mpr (by linarith only [hz']))
    filter_upwards [hlim,(cumulative_diverges h hb).eventually (eventually_gt_atTop 0)]
      with t ht hF
    exact ((div_lt_iff₀ hF).mp ht).le
  have hC := zero_lt_one.trans_le h.C_ge
  obtain ⟨N₀,hN₀,hact⟩ := hD.large_mode h hw (mul_pos hC hC)
  obtain ⟨a,ha,hs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (hq.and hact)
  refine ⟨N₀,hN₀,?_⟩
  filter_upwards [Ico_mem_nhdsLT h.positive,Ioo_mem_nhdsLT ha] with t ht ht' N hN
  have hNp := hN₀.trans_le hN
  obtain ⟨s,hs',hm,hf⟩ := high_before h hb ht (mul_pos hpos (sq_pos_of_pos hNp))
  have hsv : s ∈ Ico 0 T := ⟨ht.1.trans hs'.1.le,hs'.2⟩
  have hs₀ := hs (show s ∈ Ioo a T from ⟨ht'.1.trans hs'.1,hs'.2⟩)
  obtain ⟨n,hn,he⟩ := hs₀.2 N hN hm
  refine ⟨s,hs',hm,hf,n,hn,?_,he,?_,fun _ hL =>
    cost_of_large_mode h ht ⟨hs'.1.le,hs'.2⟩ hz hz' (hs ht').1 n he hL⟩
  · by_contra! hzero
    have he₀ := le_antisymm hzero (X.e_nonneg n 0)
    have h₁ := h.coarse_bound n hsv
    rw [he₀,mul_zero,zero_mul] at he h₁
    exact he.not_ge h₁
  · have hh := cost_of_large_mode h hsv ⟨le_rfl,hsv.2⟩ hz hz' hs₀.1 n he
      (show (1:ℝ) ∈ Icc 1 X.C from ⟨le_rfl,h.C_ge⟩)
    simp only [centerDeparture,intervalIntegral.integral_same,mul_zero,add_zero] at hh
    exact hh.trans_le hf

/-- Active frequencies for smooth solutions with arbitrary initial weights. -/
theorem DefectBudget.activation (hD : DefectBudget (Flow.physical T u) T D)
    (hpos : 0 < D) (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hb : unbounded T u) (hw : Data φ r u₀ u₁) (hz : 0 < z) (hz' : z < 4*r) :
    let X := Flow.physical T u
    ∃ N₀ > 0, ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ N ≥ N₀,
      ∃ s ∈ Ioo (T-y) T, D*N^2 < X.M2 s ∧ X.F s ≤ I T u y + D * N^2 * y ∧
        ∃ n, N ≤ freq n ∧ 0 < X.e n 0 ∧
        z * freq n * φ (freq n) < I T u y + D * N^2 * y ∧
        ∀ L ∈ Icc 1 X.C,
          z * freq n * φ (freq n) < I T u y + 2 * freq n ^ 2 * centerDeparture X L (T-y) s := by
  obtain ⟨d,hd,hd'⟩ := exists_between (show z/2 < 2*r by linarith only [hz'])
  have ht := (hw.modal hu).spend_moment ((half_pos hz).trans hd) hd'
    (smooth_moment hu ⟨le_rfl,hT⟩ _)
  obtain ⟨N₀,hN₀,hact⟩ :=
    hD.activation_tail (valid hu hT) hb hpos ht hz (by linarith only [hd])
  obtain ⟨a,ha,hs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hact
  refine ⟨N₀,hN₀,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ha)] with y hy N hN
  have hty : T-y ∈ Ioo a T := ⟨by linarith only [hy.2],sub_lt_self _ hy.1⟩
  obtain ⟨s,hs',hm,hf,n,hn,h₀,_,h₁,h₂⟩ := hs hty N hN
  rw [sub_sub_cancel] at h₁ hf
  exact ⟨s,hs',hm,hf,n,hn,h₀,h₁,h₂⟩

#print axioms DefectBudget.activation_tail
#print axioms DefectBudget.activation

end Kirchhoff.Sharp
