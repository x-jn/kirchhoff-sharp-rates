module

public import Kirchhoff.Sharp.NecessaryWeight

@[expose] public section

/-!
# A shifted endpoint comparison

The terminal time is singular, so comparing two functions diverging at
that point using only their derivatives would be inconclusive. Moving
the comparison profile a little to the right in remaining time gives
a finite value at the singular endpoint. Only derivative estimates
at points below the shifted barrier are required.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

/-- A differentiable function cannot become positive if its derivative
is nonpositive wherever the value is positive. -/
theorem no_passage {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (ha : f a ≤ 0) (hb : 0 < f b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (g t) t)
    (hn : ∀ t ∈ Ioo a b, 0 < f t → g t ≤ 0) : False := by
  have hc : ContinuousOn f (Icc a b) := fun t ht =>
    (hd t ht).continuousAt.continuousWithinAt
  have hk : IsCompact (Icc a b ∩ f ⁻¹' Iic 0) :=
    isCompact_Icc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨s,hs,hmax⟩ := hk.exists_isGreatest ⟨a,left_mem_Icc.mpr hab.le,ha⟩
  have hs' : f s ≤ 0 := hs.2
  have hsb : s < b := lt_of_le_of_ne hs.1.2 fun he => hb.not_ge (he ▸ hs')
  obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_slope f g hsb
    (hc.mono (Icc_subset_Icc_left hs.1.1))
    (fun t ht => hd _ ⟨hs.1.1.trans ht.1.le, ht.2.le⟩)
  have hta := hs.1.1.trans_lt ht.1
  have ht₀ : 0 < f t := lt_of_not_ge fun h =>
    ht.1.not_ge (hmax ⟨⟨hta.le,ht.2.le⟩,h⟩)
  have ht₁ := hn t ⟨hta,ht.2⟩ ht₀
  rw [ht'] at ht₁
  exact (div_pos (sub_pos.mpr (hs'.trans_lt hb)) (sub_pos.mpr hsb)).not_ge ht₁

/-- A lower bound at a singular endpoint, uniform under a small shift
of the comparison profile. Both arguments are times remaining. -/
theorem terminal_barrier {K D H G : ℝ → ℝ}
    (hdiv : Tendsto K (𝓝[>] 0) atTop)
    (hd : ∀ᶠ y in 𝓝[>] (0:ℝ), HasDerivAt K (-D y) y)
    (hc : ∃ a > 0, ∀ᶠ d in 𝓝[>] (0:ℝ), HasDerivAt H (-G d) d ∧
      ∀ y ∈ Ioo 0 a, K y ≤ H d → D y ≤ G d) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), H h ≤ K h := by
  obtain ⟨a,ha,hc⟩ := hc
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hc
  obtain ⟨c,hc,hc'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hd
  filter_upwards [Ioo_mem_nhdsGT ha, Ioo_mem_nhdsGT hb,
    Ioo_mem_nhdsGT hc] with h ha₁ hb₁ hc₁
  by_contra! hlow
  have hH : Tendsto H (𝓝[>] h) (𝓝 (H h)) :=
    (hb' hb₁).1.continuousAt.continuousWithinAt
  obtain ⟨d,hd',hd''⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hb₁.2)).and
    (hH.eventually_const_lt hlow)).exists
  let δ := d-h
  have hδ : δ ∈ Ioo 0 b := ⟨sub_pos.mpr hd'.1, (sub_lt_self d ha₁.1).trans hd'.2⟩
  have h₀ : Tendsto (fun y => H (y+δ)) (𝓝[>] (0:ℝ)) (𝓝 (H δ)) := by
    have hy : Tendsto (fun y => y+δ) (𝓝[>] (0:ℝ)) (𝓝 δ) := by
      have ht : Tendsto (fun y => y) (𝓝[>] (0:ℝ)) (𝓝 0) :=
        tendsto_id'.mpr nhdsWithin_le_nhds
      simpa only [zero_add] using ht.add_const δ
    exact (hb' hδ).1.continuousAt.tendsto.comp hy
  obtain ⟨z,hz,hz₀,hz₁⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT ha₁.1)).and
    ((h₀.eventually_lt_const (lt_add_one (H δ))).and
      (hdiv.eventually (eventually_ge_atTop (H δ + 1))))).exists
  have hy (y : ℝ) (hy' : y ∈ Icc z h) : y+δ ∈ Ioo 0 b :=
    ⟨add_pos (hz.1.trans_le hy'.1) hδ.1,
      (add_le_add_left hy'.2 δ).trans_lt (by unfold δ; rw [add_sub_cancel]; exact hd'.2)⟩
  apply no_passage (f := fun y => H (y+δ) - K y)
    (g := fun y => -G (y+δ) - -D y) hz.2 (sub_nonpos.mpr (hz₀.le.trans hz₁))
  · apply sub_pos.mpr
    unfold δ
    rwa [add_sub_cancel]
  · intro y hy'
    have h₁ := (hb' (hy y hy')).1.comp y ((hasDerivAt_id' y).add_const δ)
    rw [mul_one] at h₁
    exact h₁.fun_sub (hc' ⟨hz.1.trans_le hy'.1,hy'.2.trans_lt hc₁.2⟩)
  · intro y hy' hp
    apply sub_nonpos.mpr
    apply neg_le_neg
    exact (hb' (hy y (Ioo_subset_Icc_self hy'))).2 y
      ⟨hz.1.trans hy'.1,hy'.2.trans ha₁.2⟩ (sub_pos.mp hp).le

#print axioms terminal_barrier

end Kirchhoff.Sharp
