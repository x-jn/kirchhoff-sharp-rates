module

public import Kirchhoff.Sharp.IntegralPeak
public import Kirchhoff.Sharp.NecessaryBarrier

@[expose] public section

/-!
# Peaks below an upper comparison met only along a sequence

If the integral stays below a chosen multiple of its comparison function
at arbitrarily small remaining times, relative peaks can also be found
below that multiple. The argument uses a one-sided barrier on the set
where the integral is below the comparison function.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {X : Flow} {T k q d B R : ℝ}

private theorem comparison_sign {h M I : ℝ} (hd : 0 < d) (hR : 0 < R)
    (hh : 0 < h) (hh' : h < 1) (hi : 0 < R * profileTime k q h - I)
    (hj : d < k + q / log (1/h)) (hm : h*M ≤ d*I) :
    R * (-(profileTime (k+1) q h * (k+q/log (1/h)))) - -M ≤ 0 := by
  have he : profileTime k q h = h * profileTime (k+1) q h := by
    rw [profileTime, profileTime, show -(k+1) = -k-1 by ring, Real.rpow_sub_one hh.ne']
    field_simp
  have h₁ := mul_le_mul_of_nonneg_left (sub_pos.mp hi).le hd.le
  have h₂ := mul_le_mul_of_nonneg_left hj.le (mul_pos hR (profileTime_pos k q hh hh')).le
  rw [he] at h₁ h₂
  apply le_of_mul_le_mul_left _ hh
  linarith only [hm, h₁, h₂]

/-- The upper integral comparison is required only frequently. The
relative peak constant may be any strict positive fraction of k. -/
theorem capped_peak (hv : X.Valid T) (hB : 0 < B) (hd : 0 < d) (hdk : d < k) (hR : 0 < R)
    (hi : ∀ᶠ h in 𝓝[>] (0:ℝ), B * profileTime k q h ≤ X.F (T-h))
    (hu : ∃ᶠ h in 𝓝[>] (0:ℝ), X.F (T-h) < R * profileTime k q h) :
    ∃ᶠ h in 𝓝[>] (0:ℝ), d * X.F (T-h) < h * X.M2 (T-h) ∧
      X.F (T-h) < R * profileTime k q h := by
  by_contra hbad
  let K := fun h => R * profileTime k q h - X.F (T-h)
  let D := fun h => R * (-(profileTime (k+1) q h * (k+q/log (1/h)))) - -X.M2 (T-h)
  have he : ∀ᶠ h in 𝓝[>] (0:ℝ), HasDerivAt K (D h) h ∧
      (0 < K h → D h ≤ 0) ∧ (d * X.F (T-h) < h * X.M2 (T-h) → K h ≤ 0) := by
    filter_upwards [not_frequently.mp hbad, mass_deriv hv,
      Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1),
      (profileTime_factor k q).eventually_const_lt hdk] with h hn hf hh hc
    refine ⟨((profileTime_deriv hh.1 hh.2).const_mul R).fun_sub hf, ?_, ?_⟩
    · intro hk
      apply comparison_sign hd hR hh.1 hh.2 hk hc
      exact not_lt.mp (fun hlt => hn ⟨hlt, sub_pos.mp hk⟩)
    · exact fun hm => sub_nonpos.mpr (not_lt.mp (fun hl => hn ⟨hm,hl⟩))
  obtain ⟨δ,hδ,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  obtain ⟨h,hh,hh'⟩ := (hu.and_eventually
    (eventually_mem_set.mpr (Ioo_mem_nhdsGT (show 0 < δ from hδ)))).exists
  obtain ⟨a,ha,ha'⟩ := ((relative_mass_frequent hv hB hdk hi).and_eventually
    (eventually_mem_set.mpr (Ioo_mem_nhdsGT hh'.1))).exists
  have sub : Icc a h ⊆ Ioo 0 δ :=
    fun _ ht => ⟨ha'.1.trans_le ht.1, ht.2.trans_lt hh'.2⟩
  exact no_passage (f := K) (g := D) ha'.2
    ((hs (sub (left_mem_Icc.mpr ha'.2.le))).2.2 ha) (sub_pos.mpr hh)
    (fun _ ht => (hs (sub ht)).1)
    (fun _ ht => (hs (sub (Ioo_subset_Icc_self ht))).2.1)

#print axioms capped_peak

end Kirchhoff.Sharp
