module

public import Kirchhoff.Sharp.ReturnCompareFlow

@[expose] public section

/-!
# Pairing the true crossings of two distinct frequency arrays

The first trajectory supplies the positive normal speed on a segment
of ideal stopping times. At a separation beyond that segment, the
single-trajectory error is small enough without division by the gap.

Adapted from Jianuo Xu, Gevrey/EventDiffArc,
ce2beb3e420baa4b9fc26f1520cacfe27ef0c743 (CC BY 4.0).
-/

noncomputable section
namespace Kirchhoff.Gevrey.ReturnCompare.Input

open Set Modal Cascade.ShortArcs ArcStability EventDiff

variable {ι : Type*} [Fintype ι] {β H T m D ε : ℝ} {ρ σ η : ι → ℝ}
    {f₁ f₂ g₁ g₂ : ℝ → State ι} {c₁ c₂ d₁ d₂ X₁ X₂ : ℝ → ℝ}
    {s₁ s₂ S₁ S₂ L : ℝ} {k : ι}
    (h : Input β H T ε D ρ σ η f₁ f₂ g₁ g₂ c₁ c₂ d₁ d₂ X₁ X₂)

private theorem separated
    (h₁ : Single β H T ε ρ η f₁ g₁ c₁ d₁ X₁)
    (h₂ : Single β H T ε σ η f₂ g₂ c₂ d₂ X₂)
    (hm : 0 < m) (hD : 0 ≤ D)
    (hs₁ : s₁ ∈ Icc 0 T) (hs₂ : s₂ ∈ Icc 0 T) (hS₁ : S₁ ∈ Icc 0 T) (hS₂ : S₂ ∈ Icc 0 T)
    (he₁ : |s₁ - S₁| ≤ ε) (he₂ : |s₂ - S₂| ≤ ε)
    (hL : |S₁ - S₂| ≤ L * D) (hsep : m/2 ≤ slope H * EventDiff.velocity H * |S₁-S₂|) :
    |s₁ - s₂ - (S₁ - S₂)| ≤ eventError H T L m * ε * D ∧
    ‖f₁ s₁ - f₂ s₂ - (g₁ S₁ - g₂ S₂)‖ ≤ eventError H T L m * ε * D := by
  have hε := (abs_nonneg _).trans he₁
  have hH := (norm_nonneg _).trans (h₁.ideal.state_le _ hS₁)
  have hv := velocity_nonneg hH
  have hbig : 1 ≤ slope H * EventDiff.velocity H * |L| / (m/2) * D := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (half_pos hm), one_mul, mul_assoc _ |L|]
    exact hsep.trans (mul_le_mul_of_nonneg_left (hL.trans (mul_le_mul_of_nonneg_right
      (le_abs_self _) hD)) (mul_nonneg (slope_nonneg hH) hv))
  have hfactor : 2 * (1 + EventDiff.velocity H) * ε ≤ eventError H T L m * ε * D := by
    have he : 2 * (1 + EventDiff.velocity H) * (slope H * EventDiff.velocity H * |L| / (m/2)) ≤
        eventError H T L m :=
      (le_max_right ..).trans (le_add_of_nonneg_left zero_le_one)
    apply (le_mul_of_one_le_right (by positivity) hbig).trans
    exact (le_of_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hε) hD)
  rw [sub_sub_sub_comm, sub_sub_sub_comm (f₁ s₁)]
  exact ⟨(abs_sub ..).trans ((add_le_add he₁ he₂).trans ((show ε+ε ≤ 2*(1+EventDiff.velocity H)*ε by
    linarith only [mul_nonneg hv hε]).trans hfactor)), (norm_sub_le ..).trans
    ((add_le_add (individual h₁ hs₁ hS₁ he₁) (individual h₂ hs₂ hS₂ he₂)).trans
      ((le_of_eq (by ring)).trans hfactor))⟩

include h

/-- If the ideal arc is transverse on the whole segment between the
ideal stops, no bound on the difference of the ideal times is needed. -/
private theorem window (hm : 0 < m) (htiny : arcError H T * ε ≤ m/2)
    (hs₁ : s₁ ∈ Icc 0 T) (hs₂ : s₂ ∈ Icc 0 T) (hS₁ : S₁ ∈ Icc 0 T) (hS₂ : S₂ ∈ Icc 0 T)
    (hf₁ : (f₁ s₁).1 k = 0) (hf₂ : (f₂ s₂).1 k = 0)
    (hg₁ : (g₁ S₁).1 k = 0) (hg₂ : (g₂ S₂).1 k = 0)
    (he₁ : |s₁ - S₁| ≤ ε) (he₂ : |s₂ - S₂| ≤ ε)
    (hv : ∀ u ∈ uIcc S₁ S₂, m ≤ η k * (g₁ u).2 k) :
    |s₁ - s₂| ≤ timeFactor (arcFactor H T) m * D ∧
    |s₁ - s₂ - (S₁ - S₂)| ≤ timeError (arcFactor H T) m * (arcError H T * ε) * D ∧
    ‖f₁ s₁ - f₂ s₂ - (g₁ S₁ - g₂ S₂)‖ ≤
      outputError (arcFactor H T) m * (arcError H T * ε) * D := by
  have hH₀ := zero_le_one.trans h.size
  have hD := h.positive
  have hε := h.error
  have h₁ := h.left
  have h₂ := h.right
  have hC := cost_one hH₀ T
  have hK := arcFactor_le hH₀ T
  have hV : EventDiff.velocity H ≤ arcFactor H T :=
    le_add_of_nonneg_left (zero_le_one.trans hC)
  have hA := arcError_le hH₀ T
  have hdt := mul_le_mul_of_nonneg_right hK hD
  have hds := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA hε) hD
  exact sync_stopped (f := f₁) (g := f₂) (F := g₁) (G := g₂)
    (s := s₁) (t := s₂) (S := S₁) (T := S₂)
    (coordinate_le k) hm ((zero_le_one.trans hC).trans hK) hD
    hs₁ hs₂ hS₁ hS₂ left_mem_uIcc right_mem_uIcc hf₁ hf₂ hg₁ hg₂
    h₁.actual.derives h₁.ideal.derives h₂.ideal.derives
    hv
    (fun _ hu => (velocity_le h₁.ideal hu).trans hV)
    (fun u hu => (h.estimate hu).2.2.1.trans hdt)
    ((h.estimate hs₂).1.trans hdt) ((h.estimate hs₂).2.2.2.trans hds)
    (le_mul_of_one_le_left hε (hC.trans hA)) htiny he₁ he₂
    (fun _ hx _ hy hxy => tangent_change h₁ h.card hx hy hxy)

/-- Uniform two-arc estimate with an explicit error coefficient. No
division by D is used even when the two lifts coincide. -/
theorem stopped (hm : 0 < m) (htiny : arcError H T * ε ≤ m/2/2)
    (hs₁ : s₁ ∈ Icc 0 T) (hs₂ : s₂ ∈ Icc 0 T) (hS₁ : S₁ ∈ Icc 0 T) (hS₂ : S₂ ∈ Icc 0 T)
    (hf₁ : (f₁ s₁).1 k = 0) (hf₂ : (f₂ s₂).1 k = 0)
    (hg₁ : (g₁ S₁).1 k = 0) (hg₂ : (g₂ S₂).1 k = 0)
    (he₁ : |s₁ - S₁| ≤ ε) (he₂ : |s₂ - S₂| ≤ ε)
    (hL : |S₁ - S₂| ≤ L * D) (hv : m ≤ η k * (g₁ S₁).2 k) :
    |s₁ - s₂ - (S₁ - S₂)| ≤ eventError H T L m * ε * D ∧
    ‖f₁ s₁ - f₂ s₂ - (g₁ S₁ - g₂ S₂)‖ ≤ eventError H T L m * ε * D := by
  have hD := h.positive
  have hε := h.error
  rcases le_total (m/2) (slope H * EventDiff.velocity H * |S₁-S₂|) with hsep | hnear
  · exact separated h.left h.right hm hD hs₁ hs₂ hS₁ hS₂ he₁ he₂ hL hsep
  obtain ⟨_,ht,ho⟩ := h.window (half_pos hm) htiny hs₁ hs₂ hS₁ hS₂ hf₁ hf₂ hg₁ hg₂ he₁ he₂
    (normal_segment h.left.ideal h.card hS₁ hS₂ hv hnear)
  have hmax : max (timeError (arcFactor H T) (m/2) * arcError H T)
      (outputError (arcFactor H T) (m/2) * arcError H T) ≤ eventError H T L m :=
    (le_max_left ..).trans (le_add_of_nonneg_left zero_le_one)
  rw [← mul_assoc _ (arcError H T)] at ht ho
  exact ⟨ht.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (max_le_iff.mp hmax).1 hε) hD),
    ho.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (max_le_iff.mp hmax).2 hε) hD)⟩

#print axioms stopped

end Kirchhoff.Gevrey.ReturnCompare.Input
