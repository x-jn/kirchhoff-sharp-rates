module

public import Kirchhoff.Gevrey.EventDiffArc

@[expose] public section

/-!
# Two short returns with different rounded frequencies

The comparison is made in one ideal ordering. The actual frequency arrays
may differ by a small multiple of the comparison scale. The differences
of passive fields satisfy the same bound on the whole short time interval.
These are additive errors in the mixed estimate.

Adapted from Jianuo Xu, Gevrey/ArcStability and Gevrey/EventDiffArc,
ce2beb3e420baa4b9fc26f1520cacfe27ef0c743 (CC BY 4.0).
-/

noncomputable section
namespace Kirchhoff.Gevrey.ReturnCompare

open Set Modal Cascade.ShortArcs ArcStability

variable {ι : Type*} [Fintype ι] {β H T ε D P t : ℝ} {ρ σ η : ι → ℝ}
  {f g f₁ f₂ g₁ g₂ : ℝ → State ι} {c d X Y c₁ c₂ d₁ d₂ X₁ X₂ : ℝ → ℝ}

private theorem compare (hf : Arc β H T ρ f c X) (hg : Arc β H T σ g d Y)
    (hn : Fintype.card ι ≤ 3) (hH : 0 ≤ H) (hP : 0 ≤ P)
    (hi : ‖f 0 - g 0‖ ≤ H * P) (hr : ∀ i, |ρ i - σ i| ≤ P)
    (hb : ∀ s ∈ Icc 0 T, |X s - Y s| ≤ P) (ht : t ∈ Icc 0 T) :
    ‖f t - g t‖ ≤ gain H T * P ∧ |c t - d t| ≤ gain H T * P := by
  have hcd (s : ℝ) (hs : s ∈ Icc 0 T) : |c s - d s| ≤ 6 * H * ‖f s - g s‖ + P :=
    (hf.diff hg hn hs).trans (add_le_add le_rfl (hb s hs))
  have h := system_comparison (f := f) (g := g) (c := c) (d := d) hH
    (show 0 ≤ 6 * H by positivity) hP hf.rates hr hf.derives hg.derives
    hf.coeff_le hg.coeff_le hcd hg.state_le hi ht
  rw [show (1+H+H)*P*H = ((1+H+H)*H)*P by ring, gronwall_factor] at h
  let B := gronwallBound H (slope H) ((1 + H + H)*H) T
  have h' : ‖f t - g t‖ ≤ |B| * P :=
    h.trans (mul_le_mul_of_nonneg_right (le_abs_self B) hP)
  change _ ≤ (1+(1+6*H)*|B|)*P ∧ _ ≤ (1+(1+6*H)*|B|)*P
  constructor
  · linarith only [h',hP,show 0 ≤ 6*H*|B| * P by positivity]
  · refine (hcd t ht).trans ?_
    linarith only [mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ 6*H),
      show 0 ≤ |B| * P by positivity]

/-- Actual and ideal trajectories start in a common chart. Only the
first-order differences of the two rounding errors are charged. -/
structure Input (β H T ε D : ℝ) (ρ σ η : ι → ℝ) (f₁ f₂ g₁ g₂ : ℝ → State ι)
    (c₁ c₂ d₁ d₂ X₁ X₂ : ℝ → ℝ) : Prop where
  left : Single β H T ε ρ η f₁ g₁ c₁ d₁ X₁
  right : Single β H T ε σ η f₂ g₂ c₂ d₂ X₂
  card : Fintype.card ι ≤ 3
  size : 1 ≤ H
  positive : 0 ≤ D
  error : 0 ≤ ε
  unit : ε ≤ 1
  start : ‖f₁ 0 - f₂ 0‖ ≤ H * D
  lift : ‖f₁ 0 - f₂ 0 - (g₁ 0 - g₂ 0)‖ ≤ ε * D
  rates : ∀ i, |ρ i - σ i| ≤ ε * D
  passive : ∀ s ∈ Icc 0 T, |X₁ s - X₂ s| ≤ ε * D

namespace Input
variable (h : Input β H T ε D ρ σ η f₁ f₂ g₁ g₂ c₁ c₂ d₁ d₂ X₁ X₂)
include h

theorem actual (ht : t ∈ Icc 0 T) :
    ‖f₁ t - f₂ t‖ ≤ gain H T * D ∧ |c₁ t - c₂ t| ≤ gain H T * D :=
  compare h.left.actual h.right.actual h.card (zero_le_one.trans h.size) h.positive
    h.start (fun i => (h.rates i).trans (mul_le_of_le_one_left h.positive h.unit))
    (fun s hs => (h.passive s hs).trans (mul_le_of_le_one_left h.positive h.unit)) ht

theorem ideal (ht : t ∈ Icc 0 T) :
    ‖g₁ t - g₂ t‖ ≤ gain H T * (2*D) ∧ |d₁ t - d₂ t| ≤ gain H T * (2*D) := by
  have hD := h.positive
  have hi : ‖g₁ 0 - g₂ 0‖ ≤ H * (2*D) := by
    rw [show g₁ 0 - g₂ 0 =
      (f₁ 0 - f₂ 0) - (f₁ 0 - f₂ 0 - (g₁ 0 - g₂ 0)) from (sub_sub_cancel ..).symm]
    refine (norm_sub_le ..).trans ((add_le_add h.start h.lift).trans ?_)
    linarith only [mul_le_mul_of_nonneg_right (h.unit.trans h.size) hD]
  exact h.left.ideal.compare h.right.ideal h.card (zero_le_one.trans h.size)
    (by positivity) hi (fun _ _ => by simp [hD]) ht

private theorem mixed_at (ht : t ∈ Icc 0 T) :
    ‖drift ρ (c₁ t) (f₁ t) - drift ρ (c₂ t) (f₂ t) -
      (drift η (d₁ t) (g₁ t) - drift η (d₂ t) (g₂ t))‖ ≤
      slope H * ‖f₁ t - f₂ t - (g₁ t - g₂ t)‖ + remainder H * (ε*(gain H T*(2*D))) := by
  have hH := zero_le_one.trans h.size
  have hD := h.positive
  have hg := gain_one hH T
  have hp : D ≤ gain H T * (2*D) :=
    (show D ≤ 2*D by linarith).trans (le_mul_of_one_le_left (by positivity) hg)
  have hc := (h.actual ht).2.trans (mul_le_mul_of_nonneg_left
    (show D ≤ 2*D by linarith) (zero_le_one.trans hg))
  have hx := (h.passive t ht).trans (mul_le_mul_of_nonneg_left hp h.error)
  obtain ⟨hw,hd⟩ := h.ideal ht
  refine drift_mixed h.left.actual.rates h.left.rates (h.left.actual.coeff_le t ht)
    (h.left.ideal.coeff_le t ht) ?_ hc hd ?_ (h.right.ideal.state_le t ht)
    (h.right.state t ht) hw
  · refine (h.left.actual.diff h.left.ideal h.card ht).trans ?_
    rw [Pi.zero_apply,sub_zero,add_mul,one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (h.left.state t ht) (by positivity))
      (h.left.passive t ht)
  · rw [h.left.actual.coefficient t ht, h.right.actual.coefficient t ht,
      h.left.ideal.coefficient t ht, h.right.ideal.coefficient t ht, Pi.zero_apply, add_zero,
      add_zero, add_sub_add_comm, add_sub_right_comm]
    refine (abs_add_le _ _).trans ((add_le_add
      (coeff_mixed h.card β (h.left.actual.state_le t ht) (h.right.actual.state_le t ht)
        (h.left.state t ht) (h.right.state t ht) hw) hx).trans ?_)
    exact le_of_eq (by ring)

private theorem rounding (ht : t ∈ Icc 0 T) :
    ‖drift ρ (c₂ t) (f₂ t) - drift σ (c₂ t) (f₂ t)‖ ≤ remainder H * (ε*D) := by
  have hH := zero_le_one.trans h.size
  have hx := mul_nonneg h.error h.positive
  have hb := drift_bound (z := f₂ t) (w := f₂ t) hH (L := 0) le_rfl hx
    h.left.actual.rates h.rates (h.right.actual.coeff_le t ht) (h.right.actual.coeff_le t ht)
    (by simpa only [sub_self, abs_zero, zero_mul, zero_add] using hx)
    (h.right.actual.state_le t ht)
  simp only [sub_self, norm_zero, mul_zero, zero_add] at hb
  refine hb.trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (by unfold remainder; nlinarith [sq_nonneg H]) hx

private theorem spare :
    gain H T * (2*D) + D ≤ major H T * D := by
  have hD := h.positive
  have hg := gain_one (zero_le_one.trans h.size) T
  unfold major
  linarith only [mul_le_mul_of_nonneg_right (one_le_pow₀ hg (n := 2)) hD,hD]

private theorem derivative (ht : t ∈ Icc 0 T) :
    ‖drift ρ (c₁ t) (f₁ t) - drift σ (c₂ t) (f₂ t) -
      (drift η (d₁ t) (g₁ t) - drift η (d₂ t) (g₂ t))‖ ≤
      slope H * ‖f₁ t - f₂ t - (g₁ t - g₂ t)‖ + remainder H * (ε*(major H T*D)) := by
  rw [show drift ρ (c₁ t) (f₁ t) - drift σ (c₂ t) (f₂ t) -
        (drift η (d₁ t) (g₁ t) - drift η (d₂ t) (g₂ t)) =
      (drift ρ (c₁ t) (f₁ t) - drift ρ (c₂ t) (f₂ t) -
        (drift η (d₁ t) (g₁ t) - drift η (d₂ t) (g₂ t))) +
      (drift ρ (c₂ t) (f₂ t) - drift σ (c₂ t) (f₂ t)) by abel]
  refine (norm_add_le ..).trans ((add_le_add (h.mixed_at ht) (h.rounding ht)).trans ?_)
  rw [add_assoc, ← mul_add, ← mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    h.spare h.error) (remainder_pos (zero_le_one.trans h.size)).le)

private theorem control :
    major H T ≤ cost H T ∧ speed H * major H T ≤ cost H T ∧
      mixed H T * major H T ≤ cost H T := by
  have hH := zero_le_one.trans h.size
  have h1 := speed_nonneg hH
  have h2 := zero_le_one.trans (mixed_one H T)
  have h3 := add_nonneg (mul_nonneg (slope_nonneg hH) h2) (remainder_pos hH).le
  have hM := zero_le_one.trans (major_one hH T)
  unfold cost
  refine ⟨le_mul_of_one_le_left hM ?_,mul_le_mul_of_nonneg_right ?_ hM,
    mul_le_mul_of_nonneg_right ?_ hM⟩ <;> linarith only [h1,h2,h3]

theorem estimate (ht : t ∈ Icc 0 T) :
    ‖f₁ t - f₂ t‖ ≤ cost H T * D ∧ |c₁ t - c₂ t| ≤ cost H T * D ∧
    ‖drift η (d₁ t) (g₁ t) - drift η (d₂ t) (g₂ t)‖ ≤ cost H T * D ∧
    ‖f₁ t - f₂ t - (g₁ t - g₂ t)‖ ≤ cost H T * ε * D := by
  have hH := zero_le_one.trans h.size
  have hε := h.error
  have hD := h.positive
  have hg := zero_le_one.trans (gain_one hH T)
  have hm := major_one hH T
  have ha : gain H T * (2*D) ≤ major H T * D :=
    (le_add_of_nonneg_right hD).trans h.spare
  have hb : gain H T * D ≤ cost H T * D :=
    (mul_le_mul_of_nonneg_left (by linarith only [hD] : D ≤ 2*D) hg).trans
      (ha.trans (mul_le_mul_of_nonneg_right h.control.1 hD))
  obtain ⟨hs,hc⟩ := h.actual ht
  refine ⟨hs.trans hb, hc.trans hb, ?_, ?_⟩
  · obtain ⟨hx,hy⟩ := h.ideal ht
    refine (h.left.ideal.speed_bound h.right.ideal hH ht (hx.trans ha) (hy.trans ha)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h.control.2.1 hD
  let u (s : ℝ) := (f₁ s - f₂ s) - (g₁ s - g₂ s)
  let du (s : ℝ) := drift ρ (c₁ s) (f₁ s) - drift σ (c₂ s) (f₂ s) -
      (drift η (d₁ s) (g₁ s) - drift η (d₂ s) (g₂ s))
  have hu (s : ℝ) : HasDerivAt u (du s) s :=
    ((h.left.actual.derives s).sub (h.right.actual.derives s)).sub
      ((h.left.ideal.derives s).sub (h.right.ideal.derives s))
  let P := ε * (major H T * D)
  have hP : 0 ≤ P := mul_nonneg hε (mul_nonneg (zero_le_one.trans hm) hD)
  have h0 : ‖u 0‖ ≤ P := h.lift.trans
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hD hm) hε)
  have hd (s : ℝ) (hs : s ∈ Icc 0 T) :
      ‖du s‖ ≤ slope H * ‖u s‖ + remainder H * P := h.derivative hs
  have h₀ := norm_le_gronwallBound_of_norm_deriv_right_le
    (HasDerivAt.continuousOn fun s _ => hu s) (fun s _ => (hu s).hasDerivWithinAt)
    h0 (fun s hs => hd s (Ico_subset_Icc_self hs)) t ht
  rw [sub_zero] at h₀
  have h₁ := h₀.trans (gronwallBound_mono hP (mul_nonneg (remainder_pos hH).le hP)
    (slope_nonneg hH) ht.2)
  have hfac := gronwall_factor 1 (slope H) (remainder H) T P
  rw [one_mul] at hfac
  rw [hfac] at h₁
  have h₂ : ‖u t‖ ≤ mixed H T * P := h₁.trans
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)) hP)
  refine h₂.trans ?_
  dsimp only [P]
  linarith only [mul_le_mul_of_nonneg_right h.control.2.2 (mul_nonneg hε hD)]

end Input

#print axioms Input.estimate

end Kirchhoff.Gevrey.ReturnCompare
