module

public import Kirchhoff.Sharp.ReturnCompareLift
public import Kirchhoff.Sharp.ReturnCompareStop

@[expose] public section

/-!
# Recovering displacement from one pair of measured returns

The input difference is an unknown. Transversality bounds the stopped
error by a small multiple of that difference plus the measured changes.
Hyperbolicity of the full marked derivative then absorbs the unknown.
-/

noncomputable section
namespace Kirchhoff.Gevrey.ReturnCompare.Visit

open Cascade Trial EdgeTypes ArcStability Set
open Stationary (activeCost_nonneg)

variable {B : Box} {K : ℕ} {p : Pattern B K} {o : Orbit p}
    {k : EdgeTypes.K p.p Bool} {d : Bool} {ε ζ L δ D M r : ℝ}

variable (v w : Visit o k d)

theorem output
    (h : ‖v.F (o.time v.s) - w.F (o.time w.s) -
      (v.G (p.nominal o.x v.s) - w.G (p.nominal o.x w.s))‖ ≤ D) :
    ‖v.y - w.y - (nominalMap p k d v.x - nominalMap p k d w.x)‖ ≤ D := by
  apply (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h)).mpr
  intro j
  simp only [Pi.sub_apply]
  rw [← v.slot_end, ← w.slot_end, ← v.slot_ideal, ← w.slot_ideal]
  exact (slot_le _ (axes k d j).val).trans h

def Within (o : Orbit p) : Prop :=
  ∀ s : Node o.N o.w, ∀ u ∈ Icc (0:ℝ) B.D,
    |passive o s u - passiveX o s| ≤ 1 * B.tol o.J (gen s)

theorem raw (a : Accuracy B L δ ε ζ) (b : ScaleBounds B ε ζ o.J) (hu : Within o)
    (hd : ‖v.x - w.x‖ ≤ D) (he : 2 * v.err w ≤ ζ * D)
    (hL : |p.nominal o.x v.s - p.nominal o.x w.s| ≤ L * D) :
    |o.time v.s - o.time w.s| ≤ factor B L * D ∧
    (∀ u ∈ Icc (0:ℝ) B.D, |coefficient o v.s u - coefficient o w.s u| ≤ factor B L * D) ∧
    ‖v.y - w.y - (nominalMap p k d v.x - nominalMap p k d w.x)‖ ≤ δ * D := by
  have h := v.input w a b hu hd he
  have hv := crossing o v.step b
  have hw := crossing o w.step b
  obtain ⟨ht,hout⟩ := h.stopped (normal_pos B) a.tangent
    hv.duration hw.duration hv.nominal hw.nominal (v.hit b).1 (w.hit b).1
    (v.hit b).2.1 (w.hit b).2.1 hv.close hw.close hL (v.hit b).2.2
  have hD := h.positive
  refine ⟨?_,fun _ h' => (h.estimate h').2.1.trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) hD),
    v.output w (hout.trans (mul_le_mul_of_nonneg_right (a.hit.trans (min_le_left ..)) hD))⟩
  have ht' := ht.trans (mul_le_mul_of_nonneg_right (a.hit.trans (min_le_right ..)) hD)
  rw [← sub_add_cancel (o.time v.s - o.time w.s) (p.nominal o.x v.s - p.nominal o.x w.s)]
  refine (abs_add_le ..).trans ((add_le_add ht' hL).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right
    ((add_le_add le_rfl (le_abs_self L)).trans (le_max_right ..)) hD

def factorBound (B : Box) (L M ζ : ℝ) := factor B L * (4*M + 2*(2/ζ))

theorem closed (hM : 0 < M) (hL : 0 ≤ L)
    (hinv : ∀ x, ‖x‖ ≤ M * ‖x - jacobian p k d x‖)
    (hT : p.IdealTaylor L r (1/(4*M)))
    (a : Accuracy B L (1/(4*M)) ε ζ) (b : ScaleBounds B ε ζ o.J) (hu : Within o)
    (hv : ‖v.x - center p k d‖ ≤ r) (hw : ‖w.x - center p k d‖ ≤ r) :
    |o.time v.s - o.time w.s| ≤ factorBound B L M ζ * v.err w ∧
    ∀ u ∈ Icc (0:ℝ) B.D,
      |coefficient o v.s u - coefficient o w.s u| ≤ factorBound B L M ζ * v.err w := by
  let D := ‖v.x-w.x‖ + (2/ζ)*v.err w
  have hζ := a.passive_pos
  have h₀ : 0 ≤ v.err w := error_nonneg ..
  have hd : ‖v.x-w.x‖ ≤ D := le_add_of_nonneg_right (by positivity)
  have he : 2 * v.err w ≤ ζ * D := by
    dsimp only [D]
    rw [mul_add, ← mul_assoc ζ, mul_div_cancel₀ _ hζ.ne']
    exact le_add_of_nonneg_left (by positivity)
  have htN : |p.nominal o.x v.s - p.nominal o.x w.s| ≤ L * D := by
    rw [v.nominal_time,w.nominal_time]
    exact ((estimate hT k d).time hv hw).trans (mul_le_mul_of_nonneg_left hd hL)
  obtain ⟨ht,hc,ho⟩ := v.raw w a b hu hd he htN
  have hx := v.change.trans ((le_add_of_nonneg_right (activeCost_nonneg ..)).trans (v.costs w))
  have hy := w.change.trans ((le_add_of_nonneg_left (activeCost_nonneg ..)).trans (v.costs w))
  have ha := ((estimate hT k d).strict hv hw).trans
    (mul_le_mul_of_nonneg_left hd (by positivity))
  have hb : D ≤ (4*M + 2*(2/ζ))*v.err w :=
    absorb (R := 2/ζ) (D := D) (E := v.err w) (x := v.x) (y := w.x) hM hinv rfl hx hy ho ha
  have h : factor B L * D ≤ factorBound B L M ζ * v.err w := by
    rw [factorBound, mul_assoc]
    exact mul_le_mul_of_nonneg_left hb (factor_pos B L).le
  exact ⟨ht.trans h, fun u h' => (hc u h').trans h⟩

#print axioms closed

end Kirchhoff.Gevrey.ReturnCompare.Visit
