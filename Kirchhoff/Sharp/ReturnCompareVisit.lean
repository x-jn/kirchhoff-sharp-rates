module

public import Kirchhoff.Sharp.ReturnCompareDisplacement
public import Kirchhoff.Gevrey.OrbitLocalInput
public import Kirchhoff.Gevrey.IdealTaylor

@[expose] public section

/-!
# Comparing visits in one signed chart

Two sources may belong to distinct generations. Using an explicit
signed type avoids any identification of their physical labels.
-/

noncomputable section
namespace Kirchhoff.Gevrey.ReturnCompare

open Cascade Trial Filter EdgeTypes
open ActiveSlots (extract)
open Stationary (atNode mark activeCost)

variable {B : Box} {K : ℕ} {p : Pattern B K} {o : Orbit p}
    {k : EdgeTypes.K p.p Bool} {d : Bool}

/-- One inverse bound for every signed type and both sides. -/
theorem displacement (p : Pattern B K) :
    ∃ M : ℝ, 0 < M ∧ ∀ k x, ‖x‖ ≤ M * ‖x - p.leftJac k x‖ ∧
      ‖x‖ ≤ M * ‖x - p.rightJac k x‖ := by
  have exists_k (k : EdgeTypes.K p.p Bool) :
      ∃ M : ℝ, ∀ x, ‖x‖ ≤ M * ‖x - p.leftJac k x‖ ∧ ‖x‖ ≤ M * ‖x - p.rightJac k x‖ := by
    obtain ⟨_,_,hl,hdl⟩ := p.leftJac_diagonal k
    obtain ⟨_,_,hr,hdr⟩ := p.rightJac_diagonal k
    obtain ⟨L,_,hL⟩ := gap_bound B.hμ hl hdl
    obtain ⟨R,_,hR⟩ := gap_bound B.hμ hr hdr
    exact ⟨max L R, fun x => ⟨(hL x).trans (mul_le_mul_of_nonneg_right
      (le_max_left ..) (norm_nonneg _)),(hR x).trans (mul_le_mul_of_nonneg_right
      (le_max_right ..) (norm_nonneg _))⟩⟩
  choose C hC using exists_k
  have hall : ∀ᶠ M in atTop, ∀ k, C k ≤ M :=
    eventually_all.mpr fun k => eventually_ge_atTop (C k)
  obtain ⟨M,hM,hbound⟩ := ((eventually_gt_atTop 0).and hall).exists
  refine ⟨M,hM,fun k x => ?_⟩
  exact ⟨(hC k x).1.trans (mul_le_mul_of_nonneg_right (hbound k) (norm_nonneg _)),
    (hC k x).2.trans (mul_le_mul_of_nonneg_right (hbound k) (norm_nonneg _))⟩

/-- The distinguished oscillator has index `pair k d 0`. -/
structure Visit (o : Orbit p) (k : EdgeTypes.K p.p Bool) (d : Bool) where
  s : Node o.N o.w
  t : Node o.N o.w
  step : Step s t
  same : chart s = chart t
  key : k = kind p.p p.tag s.1
  side : if d then 0 < (Wiring.time s).val else (Wiring.time s).val < 0

/-- The sign convention is d = false on the outgoing half. -/
def visit (o : Orbit p) (k : EdgeTypes.K p.p Bool) (e : Fin (4*o.N)) (out : Bool)
    (i : ℕ) (hk : k = kind p.p p.tag e) (hi : i < o.w (mark e out)) :
    Visit o k (!out) where
  s := atNode o.w e out i
  t := atNode o.w e out (i+1)
  step := Stationary.step_at hi
  same := by simp
  key := hk
  side := by
    rw [Wiring.index_time, Stationary.index_at hi.le, Stationary.edge_at]
    cases out <;> simp [mark] at hi ⊢ <;> omega

def representative (d : Bool) : ℤ := if d then 1 else -1

def center (p : Pattern B K) (k : EdgeTypes.K p.p Bool) (d : Bool) :=
  if d then p.z' k else p.z k

def jacobian (p : Pattern B K) (k : EdgeTypes.K p.p Bool) (d : Bool) :=
  if d then p.rightJac k else p.leftJac k

def nominalMap (p : Pattern B K) (k : EdgeTypes.K p.p Bool) (d : Bool) :=
  p.familyMap k (representative d)

theorem estimate {L r δ : ℝ} (h : p.IdealTaylor L r δ) (k : EdgeTypes.K p.p Bool) (d : Bool) :
    SectionEstimate (p.idealTime k (representative d)) (nominalMap p k d) (jacobian p k d)
      (center p k d) L r δ := by
  cases d
  · exact h.left k (-1) (by decide)
  · exact h.right k 1 (by decide)

namespace Visit

variable (v : Visit o k d)

theorem count : Fintype.card (S k) = slotCount (edge v.s) :=
  (congrArg (fun l => Fintype.card (S l)) v.key).trans (kind_card p.p p.tag v.s.1)

theorem count' : Fintype.card (S k) = slotCount (edge v.t) :=
  v.count.trans (congrArg slotCount v.step.1)

abbrev x := extract (profileSlot v.s (I k) v.count) (o.x v.s)
abbrev y := extract (profileSlot v.t (I k) v.count') (o.x v.t)

theorem change : ‖v.y - v.x‖ ≤ activeCost o v.s v.t := by
  apply (pi_norm_le_iff_of_nonneg (Stationary.activeCost_nonneg ..)).mpr
  intro j
  have he : profileSlot v.s (I k) v.count j = profileSlot v.t (I k) v.count' j :=
    Subtype.ext (IdealSlot.mode_label (k := k) v.s v.t v.count v.count' v.step.1 v.same j)
  change ‖o.x v.t (profileSlot v.t (I k) v.count' j) -
    o.x v.s (profileSlot v.s (I k) v.count j)‖ ≤ _
  rw [← he]
  exact Stationary.activeCost_bound o v.s v.t _ (profileSlot_active (I k) v.count j)

theorem chart_eq : chart v.s = edge v.s + d.toNat := by
  have hs := v.side
  rw [Wiring.chart_time]
  cases d
  · exact ite_eq_left (show (Wiring.time v.s).val < 0 from hs).le
  · exact ite_eq_right (show 0 < (Wiring.time v.s).val from hs).not_ge

theorem tag_eq : Cut.tag (Wiring.time v.s).val = Cut.tag (representative d) := by
  have h := v.side
  cases d
  · exact (Cut.tag_left h).trans (Cut.tag_left (by decide : (-1 : ℤ) < 0)).symm
  · exact (Cut.tag_right h).trans (Cut.tag_right (by decide : (0 : ℤ) < 1)).symm

theorem nominal_time : p.nominal o.x v.s = p.idealTime k (representative d) v.x := by
  have h : p.nominal o.x v.s = p.idealTime k (Wiring.time v.s).val v.x := by
    let s := v.s
    have q : ∀ (l : EdgeTypes.K p.p Bool), l = kind p.p p.tag s.1 →
        ∀ (hs : Fintype.card (S l) = slotCount (edge s)),
        p.nominal o.x s = p.idealTime l (Wiring.time s).val
          (extract (profileSlot s (I l) hs) (o.x s)) := by
      rintro _ rfl _
      rfl
    exact q _ v.key v.count
  rw [h,Pattern.idealTime,Pattern.idealTime,v.tag_eq]

theorem map_eq : nominalMap p k d = p.familyMap k (Wiring.time v.s).val := by
  funext z
  unfold nominalMap Pattern.familyMap EdgeSampling.maps Cut.F
  rw [v.tag_eq]

theorem near {r : ℝ} (hr : ‖Stationary.retained o v.s - Stationary.center o v.s‖ ≤ r) :
    ‖v.x - center p k d‖ ≤ r := by
  have hs := v.side
  have hcen : Stationary.center o v.s = center p (kind p.p p.tag v.s.1) d := by
    unfold Stationary.center center
    cases d
    · exact ite_eq_left (show (Wiring.time v.s).val < 0 from hs).le
    · exact ite_eq_right (show 0 < (Wiring.time v.s).val from hs).not_ge
  rw [hcen] at hr
  have q : ∀ (l : EdgeTypes.K p.p Bool), l = kind p.p p.tag v.s.1 →
      ∀ (hl : Fintype.card (S l) = slotCount (edge v.s)),
      ‖extract (profileSlot v.s (I l) hl) (o.x v.s) - center p l d‖ ≤ r := by
    rintro _ rfl _
    exact hr
  exact q _ v.key v.count

end Visit

#print axioms displacement

end Kirchhoff.Gevrey.ReturnCompare
