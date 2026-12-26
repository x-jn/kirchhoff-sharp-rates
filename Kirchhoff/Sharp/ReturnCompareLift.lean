module

public import Kirchhoff.Sharp.ReturnCompareAxes
public import Kirchhoff.Sharp.ReturnCompareFlow

@[expose] public section

/-!
# Restoring the omitted coordinates in a common order

A uniform displacement estimate requires a small coefficient multiplying
the input difference. The old-field increment itself can be charged
with a larger fixed constant.
-/

noncomputable section
namespace Kirchhoff.Gevrey.ReturnCompare

open Cascade Trial EdgeTypes ArcStability Modal
open ReturnResidual (reorder)
open Stationary (activeCost activeCost_nonneg tol_le_activeCost)

variable {B : Box} {K : ℕ} {p : Pattern B K} {o : Orbit p}
    {k : EdgeTypes.K p.p Bool} {d : Bool} {ε ζ L δ C D : ℝ}

/-- Two measured changes in the retained coordinates and the two
differences of passive square sums at the sources. -/
def error (o : Orbit p) (s t s' t' : Node o.N o.w) :=
  activeCost o s t + activeCost o s' t' + |passiveX o s - passiveX o s'| +
    |passiveV o s - passiveV o s'|

theorem error_nonneg (o : Orbit p) (s t s' t' : Node o.N o.w) : 0 ≤ error o s t s' t' :=
  add_nonneg (add_nonneg (add_nonneg (activeCost_nonneg ..) (activeCost_nonneg ..))
    (abs_nonneg _)) (abs_nonneg _)

namespace Visit
variable (v w : Visit o k d)

abbrev err := error o v.s v.t w.s w.t

theorem costs : activeCost o v.s v.t + activeCost o w.s w.t ≤ v.err w :=
  le_add_of_le_of_nonneg (le_add_of_nonneg_right (abs_nonneg _)) (abs_nonneg _)

theorem fields : |passiveX o v.s - passiveX o w.s| ≤ v.err w ∧
    |passiveV o v.s - passiveV o w.s| ≤ v.err w := by
  have h := add_nonneg (activeCost_nonneg o v.s v.t) (activeCost_nonneg o w.s w.t)
  exact ⟨le_add_of_le_of_nonneg (le_add_of_nonneg_left h) (abs_nonneg _),
    le_add_of_nonneg_left (add_nonneg h (abs_nonneg _))⟩

theorem tol : B.tol o.J (gen v.s) + B.tol o.J (gen w.s) ≤ v.err w :=
  (add_le_add (tol_le_activeCost ..) (tol_le_activeCost ..)).trans (v.costs w)

theorem row_diff (i : Axis k) (hi : i ≠ pair k d 0) :
    ‖v.row i - w.row i‖ ≤ ‖v.x - w.x‖ := by
  obtain ⟨j,hj⟩ := (axes k d).surjective ⟨i,hi⟩
  have he : (axes k d j).val = i := congrArg Subtype.val hj
  rw [← he, v.slot_start, w.slot_start]
  exact norm_le_pi_norm (v.x - w.x) j

theorem margin : B.d^2 ≤ Mark.margin B.β B.E 0 0 (pair k d 0) v.row := by
  have h := (o.short.bounds v.s).estimates.hmargin
  rw [← v.omitted_eq,Trial.margin_equiv] at h
  exact h

theorem small (b : ScaleBounds B ε ζ o.J) :
    |passiveX o v.s| ≤ ζ ∧ |passiveV o v.s| ≤ ζ := by
  have h := (o.short.bounds v.s).estimates
  constructor
  · simpa only [ShortFixed.B,sub_zero] using h.hx.trans b.start
  · simpa only [ShortFixed.G,sub_zero] using h.hv.trans b.start

theorem restore (A G : ℝ) :
    reorder v.e (Mark.restore B.β B.E A G (activeMark v.s)
      (fun i => o.x v.s i.val)) = Mark.restore B.β B.E A G (pair k d 0) v.row := by
  rw [← v.omitted_eq]
  exact Trial.restore_equiv v.e B.β B.E A G (pair k d 0) (fun i => o.x v.s i.val)

theorem start_F :
    v.F 0 = EventDiff.lift B.β B.E (pair k d 0) v.row (passiveX o v.s) (passiveV o v.s) := by
  rw [F, actual_zero, EventDiff.lift, v.restore]
  rfl

theorem start_G :
    v.G 0 = Mark.restore B.β B.E 0 0 (pair k d 0) v.row := by
  rw [G, ideal_zero, v.restore]

theorem start (a : Accuracy B L δ ε ζ) (b : ScaleBounds B ε ζ o.J)
    (hD : 0 ≤ D) (hd : ‖v.x - w.x‖ ≤ D) (he : v.err w ≤ ζ * D) :
    ‖v.F 0 - w.F 0‖ ≤ size B * D ∧
    ‖v.F 0 - w.F 0 - (v.G 0 - w.G 0)‖ ≤ ε * D := by
  obtain ⟨hx,hv⟩ := v.small b
  obtain ⟨hy,hw⟩ := w.small b
  have h := EventDiff.lift_diff v.card B.hβ.1.le B.hE.1.le B.hd hD
    (a.passive.trans a.unit) a.margin v.margin w.margin
    (fun i hi => (v.row_diff w i hi).trans hd) hx hv hy hw
    ((v.fields w).1.trans he) ((v.fields w).2.trans he)
  rw [v.start_F,w.start_F,v.start_G,w.start_G]
  exact ⟨h.1.trans (mul_le_mul_of_nonneg_right (size_lift B) hD),
    h.2.1.trans (mul_le_mul_of_nonneg_right a.lift hD)⟩

theorem rate_diff (i : Axis k) : |v.ρ i - w.ρ i| ≤ v.err w := by
  apply (abs_sub_le (v.ρ i) (nominalRate p k i) (w.ρ i)).trans
  rw [abs_sub_comm (nominalRate p k i)]
  exact (add_le_add (v.rounded i) (w.rounded i)).trans (v.tol w)

theorem passive_diff
    (hd : ∀ s : Node o.N o.w, ∀ u ∈ Set.Icc (0:ℝ) B.D,
      |passive o s u - passiveX o s| ≤ 1 * B.tol o.J (gen s))
    (u : ℝ) (hu : u ∈ Set.Icc 0 B.D) :
    |passive o v.s u - passive o w.s u| ≤ 2 * v.err w := by
  have h₁ := abs_sub_le (passive o v.s u) (passiveX o v.s) (passive o w.s u)
  have h₂ := abs_sub_le (passiveX o v.s) (passiveX o w.s) (passive o w.s u)
  rw [abs_sub_comm (passiveX o w.s)] at h₂
  linarith only [h₁,h₂,hd v.s u hu,hd w.s u hu,(v.fields w).1,v.tol w]

theorem input (a : Accuracy B L δ ε ζ) (b : ScaleBounds B ε ζ o.J)
    (hwithin : ∀ s : Node o.N o.w, ∀ u ∈ Set.Icc (0:ℝ) B.D,
      |passive o s u - passiveX o s| ≤ 1 * B.tol o.J (gen s))
    (hd : ‖v.x - w.x‖ ≤ D) (he : 2 * v.err w ≤ ζ * D) :
    Input B.β (size B) B.D ε D v.ρ w.ρ (nominalRate p k) v.F w.F v.G w.G
      (coefficient o v.s) (coefficient o w.s) (nominalCoeff o v.s) (nominalCoeff o w.s)
      (passive o v.s) (passive o w.s) := by
  have hD := (norm_nonneg _).trans hd
  have he' : v.err w ≤ ζ * D :=
    (le_mul_of_one_le_left (error_nonneg ..) one_le_two).trans he
  have hz := mul_le_mul_of_nonneg_right a.passive hD
  obtain ⟨hx,hy⟩ := v.start w a b hD hd he'
  exact ⟨v.single b a.passive, w.single b a.passive, v.card, size_one B, hD, a.positive.le,
    a.unit, hx, hy, fun i => (v.rate_diff w i).trans (he'.trans hz),
    fun u hu => (v.passive_diff w hwithin u hu).trans (he.trans hz)⟩

end Visit

#print axioms Visit.input

end Kirchhoff.Gevrey.ReturnCompare
