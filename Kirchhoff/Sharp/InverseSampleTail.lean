module

public import Kirchhoff.Sharp.InverseSampleScale
public import Kirchhoff.Sharp.AsymptoticDefect

@[expose] public section

/-!
# Passage estimates beyond a jump of the sampled cost

A cutoff larger than the inverse by any fixed factor is in the
superlevel set. At twice the inverse one still sees the full order
of the remaining-time tail.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary Gevrey MeasureTheory
open scoped Topology

variable {a K V z D T x₀ : ℝ} {L : Shift} {φ G X : ℝ → ℝ} {u : ℝ → ℝ → ℝ}

theorem Window.tail_at_scale (h : Window a L φ) (ha : 1 < a)
    (hp : 0 < φ 1) (hm : MonotoneOn φ (Ici 1)) (hV : 0 < V) :
    Comparable atTop (fun x => continuousTail φ (V*x)) (continuousTail φ) := by
  have ha' := one_pos.trans ha
  obtain ⟨c,hc,C,hC,h₁⟩ := h.tail_bounds ha hp hm one_pos ha'
  obtain ⟨d,hd,D,hD,h₂⟩ := h.tail_bounds ha hp hm hV (mul_pos hV ha')
  have ht : Tendsto (fun x => V*x) atTop atTop := tendsto_id.const_mul_atTop hV
  refine ⟨d/C,by positivity,D/c,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),ht.eventually (eventually_ge_atTop 1)] with x hx hv
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near hx ha
  have hx' : x ≤ a*a^j := by simpa only [pow_succ'] using hj'.le
  obtain ⟨_,hl,hu⟩ := h₁ j x hx (by simpa using hj) hx'
  obtain ⟨_,hl',hu'⟩ := h₂ j _ hv (mul_le_mul_of_nonneg_left hj hV.le)
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hx' hV.le)
  constructor
  · exact (mul_le_mul_of_nonneg_left hu (div_pos hd hC).le).trans
      (le_trans (le_of_eq (by field_simp)) hl')
  · exact hu'.trans (le_trans (le_of_eq (by field_simp))
      (mul_le_mul_of_nonneg_left hl (div_pos hD hc).le))

theorem Window.sampled_tail_scale (h : Window a L φ) (ha : 1 < a)
    (hg : 1 < a * L.d) (hK : 0 ≤ K) (hV : 0 < V) :
    Comparable atTop (fun x => costTail (costEnvelope φ K) (V*x))
      (costTail (costEnvelope φ K)) := by
  have ht : Tendsto (fun x => V*x) atTop atTop := tendsto_id.const_mul_atTop hV
  have hc := (h.adjusted_sampled_tail ha hg hK).2
  have hp := h.lowerWeight_pos ha hg.le one_pos
  have hm := (h.lowerWeight_mono ha hg.le).mono (Ici_subset_Ioi.mpr one_pos)
  exact (hc.comp ht).trans (((h.minorant ha hg.le).tail_at_scale ha hp hm hV).trans hc.symm)

theorem CostEstimate.larger (h : CostEstimate G z D T u)
    (hz : 0 < z) (hg : Tendsto G atTop atTop) (hm : MonotoneOn G (Ici x₀))
    (ht : Tendsto X (𝓝[>] (0:ℝ)) atTop)
    (hx : ∀ᶠ s in 𝓝[>] (0:ℝ), costInverse G x₀ (I T u s / z) < X s) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < costTail G (X s) ∧ z * costTail G (X s) ≤ D*s := by
  obtain ⟨b,hb,h₁⟩ := h
  filter_upwards [ht.eventually h₁,ht.eventually (eventually_gt_atTop 0),
    ht.eventually (eventually_ge_atTop x₀),hx,Ioo_mem_nhdsGT hb] with s h₂ hp hx₀ hx' hs
  have h₃ := (div_le_iff₀' hz).mp (le_of_costInverse_lt hg hm hx')
  have h₄ := h₂.2 s hs h₃
  have h₅ := div_le_div_of_nonneg_right h₃ (sq_nonneg (X s))
  rw [mul_div_assoc] at h₅
  refine ⟨costTail_pos hg hm hp hx₀ h₂.1,?_⟩
  unfold costTail
  linarith only [h₄,h₅]

/-- The comparison constant is chosen before the wave and the radius. -/
theorem Window.sampled_tail_control (h : Window a L φ) (ha : 1 < a)
    (hg : 1 < a * L.d) (hK : 0 ≤ K) :
    let G := costEnvelope φ K
    ∃ c > 0, ∀ {z D T : ℝ} {u : ℝ → ℝ → ℝ}, 0 < z → CostEstimate G z D T u →
      let N := fun s => costInverse G 0 (I T u s/z)
      Tendsto N (𝓝[>] (0:ℝ)) atTop →
      ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < costTail G (N s) ∧
        c * costTail G (N s) ≤ costTail G (2*N s) ∧ z * costTail G (2*N s) ≤ D*s := by
  let G := costEnvelope φ K
  have hg' := costEnvelope_tendsto φ hK
  have hm := (costEnvelope_mono φ hK).monotoneOn (Ici 0)
  obtain ⟨c,hc,_,_,he⟩ := h.sampled_tail_scale ha hg hK zero_lt_two
  refine ⟨c,hc,?_⟩
  intro z D T u hz hest N ht
  have hp := ht.eventually (eventually_gt_atTop 0)
  have hx : ∀ᶠ s in 𝓝[>] (0:ℝ), N s < 2 * N s :=
    hp.mono fun _ hs => lt_mul_of_one_lt_left hs one_lt_two
  have h₂ := hest.larger hz hg' hm (ht.const_mul_atTop zero_lt_two) hx
  obtain ⟨_,_,hi⟩ := hest
  filter_upwards [hp,ht.eventually hi,ht.eventually he,h₂] with s hs hi' hc' h₂'
  exact ⟨costTail_pos hg' hm hs hs.le hi'.1,hc'.1,h₂'.2⟩

#print axioms Window.tail_at_scale
#print axioms Window.sampled_tail_scale
#print axioms CostEstimate.larger
#print axioms Window.sampled_tail_control

end Kirchhoff.Sharp
