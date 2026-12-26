module

public import Kirchhoff.Sharp.InverseDoubleNecessary

@[expose] public section

/-!
# Accumulated mass at double-logarithmic scale

The upper estimate needs the physical equation only through the identity
for the derivative of the integral. The lower estimate is universal whenever
the prescribed spectral radius is positive and the mass is unbounded.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {X : Flow} {T r q C p : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

private theorem unlog_bound {x m : ℝ} (hm : 0 ≤ m) (hb : log (log m) ≤ x) :
    m^2 ≤ exp (2 * exp x) := by
  have hu : m ≤ exp (exp x) := by
    rcases le_or_gt m 1 with h | h
    · exact h.trans (one_lt_exp_iff.mpr (exp_pos x)).le
    · exact (log_le_iff_le_exp (one_pos.trans h)).mp ((log_le_iff_le_exp (log_pos h)).mp hb)
  rw [two_mul, exp_add, ← sq]
  exact pow_le_pow_left₀ hm hu 2

private theorem relog_bound {x z B : ℝ} (hz : 1 < z) (hB : 0 < B) (h₁ : log B ≤ exp x)
    (h₂ : log 3 ≤ x) (hb : z ≤ B * exp (2 * exp x)) : log (log z) ≤ 2*x := by
  have hu := log_le_log (one_pos.trans hz) hb
  rw [log_mul hB.ne' (exp_pos _).ne', log_exp] at hu
  have h : log z ≤ 3 * exp x := by linarith only [hu, h₁]
  have hh := log_le_log (log_pos hz) h
  rw [log_mul (by norm_num) (exp_pos _).ne', log_exp] at hh
  linarith only [hh, h₂]

theorem double_integral_upper (hv : X.Valid T) (hp : p < 0) (hC : 0 < C)
    (hM : ∀ᶠ t in 𝓝[<] T, log (log (X.M t)) ≤ C * (T-t) ^ p)
    (hI : ∀ᶠ h in 𝓝[>] (0:ℝ), 1 < X.F (T-h)) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), log (log (X.F (T-h))) ≤ 2*C * h^p := by
  obtain ⟨b, hb, hb'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hM
  obtain ⟨t₀, ht₀, ht₁⟩ := exists_between (max_lt hb hv.positive)
  obtain ⟨htb, ht⟩ := max_lt_iff.mp ht₀
  let B := |X.F t₀| + T
  have hB : 0 < B := add_pos_of_nonneg_of_pos (abs_nonneg _) hv.positive
  have hc := (tendsto_rpow_neg_nhdsGT_zero hp).const_mul_atTop hC
  filter_upwards [hI, Ioo_mem_nhdsGT (sub_pos.mpr ht₁), hc.eventually (eventually_ge_atTop (log 3)),
    (Real.tendsto_exp_atTop.comp hc).eventually (eventually_ge_atTop (log B))]
    with h hi hh hx hx'
  rw [mul_assoc]
  apply relog_bound hi hB hx' hx
  have htt : t₀ < T-h := by linarith only [hh.2]
  have hT := sub_lt_self T hh.1
  have hD (z : ℝ) (hz : z ∈ Icc t₀ (T-h)) : HasDerivAt X.F (X.M2 z) z :=
    (hv.F_deriv ⟨ht.le.trans hz.1, hz.2.trans_lt hT⟩).hasDerivAt (Ici_mem_nhds (ht.trans_le hz.1))
  obtain ⟨v, hv₀, hv₁⟩ := exists_hasDerivAt_eq_slope X.F X.M2 htt
    (fun z hz => (hD z hz).continuousAt.continuousWithinAt)
    (fun z hz => hD z (Ioo_subset_Icc_self hz))
  have hvt : v ∈ Ico 0 T := ⟨(ht.trans hv₀.1).le, hv₀.2.trans hT⟩
  have hm₀ : log (log (X.M v)) ≤ C * h ^ p :=
    (hb' (show v ∈ Ioo b T from ⟨htb.trans hv₀.1, hvt.2⟩)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hh.1
        (by linarith only [hv₀.2] : h ≤ T-v) hp.le) hC.le)
  have hs := unlog_bound (show 0 ≤ X.M v from Real.sqrt_nonneg _) hm₀
  rw [hv.sq hvt] at hs
  rw [eq_div_iff (sub_pos.mpr htt).ne'] at hv₁
  let E := exp (2 * exp (C*h^p))
  have hy : 1 ≤ E := (one_lt_exp_iff.mpr (by positivity)).le
  have hF : X.F t₀ ≤ |X.F t₀| * E :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hy)
  have hd := mul_le_mul hs (by linarith only [ht, hh.1] : T-h-t₀ ≤ T)
    (sub_pos.mpr htt).le (one_pos.trans_le hy).le
  change X.F (T-h) ≤ (|X.F t₀| + T) * E
  rw [add_mul, mul_comm T E]
  exact le_trans (by linarith only [hv₁] :
    X.F (T-h) ≤ X.F t₀ + X.M2 v * (T-h-t₀)) (add_le_add hF hd)

/-- The lower bound from the necessary clock is attained at the same
logarithmic level as the upper bound from the mass profile. -/
theorem double_integral_rate (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hr : 0 < r) (hw : Data (doubleWeight q) r u₀ u₁) (hb : unbounded T u)
    (hM : Comparable (𝓝[<] T) (fun t => log (log (M u t)))
      (fun t => (T-t) ^ (-1 / (q-1)))) :
    Comparable (𝓝[>] (0:ℝ)) (fun h => log (log (I T u h))) (fun h => h ^ (-1 / (q-1))) := by
  obtain ⟨hq, ⟨m, hm, hi⟩, _⟩ := double_necessary hu hT hr hw hb
  obtain ⟨_, _, C, hC, he⟩ := hM
  have hp : -1 / (q-1) < 0 := div_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr hq)
  refine ⟨m, hm, 2*C, by positivity, ?_⟩
  exact (hi.mono fun _ ht => ht.2).and (double_integral_upper (valid hu hT) hp hC
    (he.mono fun _ ht => ht.2) (hi.mono fun _ ht => ht.1))

#print axioms double_integral_upper
#print axioms double_integral_rate

end Kirchhoff.Sharp
