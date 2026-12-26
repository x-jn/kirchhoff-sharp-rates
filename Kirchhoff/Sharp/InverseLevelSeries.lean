module

public import Kirchhoff.Sharp.InverseLevelDomain

@[expose] public section

/-!
# Exact passage series on the integer spectrum

The envelope is constant on (n−1,n]. The contribution of this cell
is the positive excess at n times the decrement of the reciprocal
square. The first cell disappears once the level reaches z G(1).
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary Gevrey MeasureTheory
open scoped Topology

variable {a K z B x : ℝ} {k : ℕ} {L : Shift} {φ : ℝ → ℝ}

def levelIntegerTerm (φ : ℝ → ℝ) (K z B : ℝ) (k : ℕ) : ℝ :=
  max (z * costEnvelope φ K (freq (k+1)) - B) 0 * (1/freq k^2 - 1/freq (k+1)^2)

theorem costEnvelope_cell (φ : ℝ → ℝ) (K : ℝ) (hx : x ∈ Ioc (freq k) (freq (k+1))) :
    costEnvelope φ K x = costEnvelope φ K (freq (k+1)) := by
  have h (n : ℕ) : x ≤ freq n ↔ freq (k+1) ≤ freq n := by
    refine ⟨fun hn => ?_,fun hn => hx.2.trans hn⟩
    have h₀ := hx.1.trans_le hn
    have h₁ : k < n := by
      unfold freq at h₀
      have h₂ : (k:ℝ) < n := by linarith only [h₀]
      exact_mod_cast h₂
    unfold freq
    exact add_le_add (Nat.cast_le.mpr (Nat.succ_le_iff.mpr h₁)) le_rfl
  simp only [costEnvelope,h]

theorem levelTail_series (hK : 0 ≤ K) (hz : 0 < z) (hB : z * costEnvelope φ K 1 ≤ B)
    (hi : IntegrableOn (fun v => max (z*costEnvelope φ K v-B) 0 / v^3) (Ioi 0)) :
    HasSum (levelIntegerTerm φ K z B) (levelTail (costEnvelope φ K) z B) := by
  let S := fun j : ℕ => Ioc (freq j) (freq (j+1))
  let f := fun v => max (z*costEnvelope φ K v-B) 0 / v^3
  have hm : Monotone freq := fun _ _ h => add_le_add (Nat.cast_le.mpr h) le_rfl
  have ht : Tendsto freq atTop atTop := tendsto_atTop_mono
    (fun n => show (n:ℝ) ≤ freq n from le_add_of_nonneg_right zero_le_one)
    tendsto_natCast_atTop_atTop
  have hu : ⋃ j, S j = Ioi 1 := by
    have h := iUnion_Ioc_map_succ_eq_Ioi (f := freq) (fun j => hm bot_le)
      (not_bddAbove_of_tendsto_atTop ht)
    change (⋃ j, S j) = Ioi (freq 0) at h
    rwa [show freq 0 = 1 by simp [freq]] at h
  have hj : IntegrableOn f (⋃ j, S j) := by
    rw [hu]
    exact hi.mono_set (Ioi_subset_Ioi zero_le_one)
  have hs := (hasSum_integral_iUnion (fun _ => measurableSet_Ioc)
    hm.pairwise_disjoint_on_Ioc_succ hj).mul_left (2:ℝ)
  have hzero (v : ℝ) (hv : v ∈ Ioc (0:ℝ) 1) : f v = 0 := by
    have hv' := (mul_le_mul_of_nonneg_left (costEnvelope_mono φ hK hv.2) hz.le).trans hB
    unfold f
    rw [max_eq_right (sub_nonpos.mpr hv'), zero_div]
  have hfirst : (∫ v in Ioi (0:ℝ), f v) = ∫ v in Ioi (1:ℝ), f v := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi zero_le_one)),
      setIntegral_eq_zero_of_forall_eq_zero hzero,zero_add]
  have hstep : (fun j => 2 * (∫ v in S j, f v)) = levelIntegerTerm φ K z B := by
    funext j
    let d := max (z*costEnvelope φ K (freq (j+1))-B) 0
    have he : EqOn f (fun v => d / v^3) (S j) := by
      intro v hv
      unfold f
      rw [costEnvelope_cell φ K hv]
    obtain ⟨hl,hel⟩ := ClockIntegral.inverse_cube (freq_pos j) d
    obtain ⟨hr,her⟩ := ClockIntegral.inverse_cube (freq_pos (j+1)) d
    rw [← Ioc_union_Ioi_eq_Ioi (hm (Nat.le_succ j)),
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hl.mono_set Ioc_subset_Ioi_self) hr] at hel
    have hsi : MeasurableSet (S j) := measurableSet_Ioc
    rw [setIntegral_congr_fun hsi he]
    change 2 * (∫ v in Ioc (freq j) (freq (j+1)), d / v^3) =
      d * (1 / freq j^2 - 1 / freq (j+1)^2)
    rw [mul_sub,← mul_div_assoc,← mul_div_assoc,mul_one]
    linarith only [hel,her]
  change HasSum (fun j => 2 * (∫ v in S j, f v)) (2 * (∫ v in (⋃ j, S j), f v)) at hs
  rw [hstep,hu,← hfirst] at hs
  exact hs

theorem Window.sampled_level_series (hw : Window a L φ) (ha : 1 < a)
    (hg : 1 < a * L.d) (hK : 0 ≤ K) (hz : 0 < z) (hB : z * costEnvelope φ K 1 ≤ B) :
    HasSum (levelIntegerTerm φ K z B) (levelTail (costEnvelope φ K) z B) :=
  levelTail_series hK hz hB (hw.sampled_level_integrable ha hg hK hz hB)

#print axioms costEnvelope_cell
#print axioms levelTail_series
#print axioms Window.sampled_level_series

end Kirchhoff.Sharp
