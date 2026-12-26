module

public import Kirchhoff.Sharp.ReturnCompareVisit
public import Kirchhoff.Gevrey.ArcStabilityPair
public import Kirchhoff.Gevrey.ScaleRounding

@[expose] public section

/-!
# Reordering the two active systems

The abstract axes are those of the common signed type. Each source
uses its own map into the finite set of physical modes. On a return
the source and the target omit the same coordinate.
-/

noncomputable section
namespace Kirchhoff.Gevrey.ReturnCompare

open Cascade Trial EdgeTypes ArcStability
open ReturnResidual (reorder)

variable {B : Box} {K : ℕ} {p : Pattern B K} {o : Orbit p}
    {k : EdgeTypes.K p.p Bool} {d : Bool} {ε ζ : ℝ}

abbrev nominalRate (p : Pattern B K) (k : EdgeTypes.K p.p Bool) :=
  EdgeTypes.freq B.a B.f B.g p.b k

namespace Visit
variable (v : Visit o k d)

theorem side_count : Fintype.card {i : Axis k // i ≠ pair k d 0} = slotCount (edge v.s) :=
  (card_side k d).trans ((card_S k).symm.trans v.count)

abbrev e := profileEquiv v.s (pair k d 0) (inside k d) v.side_count

abbrev F (u : ℝ) := reorder v.e (actual o v.s u)
abbrev G (u : ℝ) := reorder v.e (ideal o v.s u)
abbrev ρ (j : Axis k) := actualRate o v.s (v.e j)
abbrev row (j : Axis k) := o.x v.s (v.e j).val

include v in
theorem card : Fintype.card (Axis k) ≤ 3 := by
  rw [Fintype.card_congr v.e]
  exact active_card_bound v.s

theorem omitted_eq : v.e (pair k d 0) = activeMark v.s :=
  profileEquiv_omitted ..

theorem target_eq : v.e (pair k d 0) = v.step.targetMark := by
  rw [v.omitted_eq]
  apply Subtype.ext
  apply Subtype.ext
  change omitted v.s = omitted v.t
  rw [omitted,omitted,v.same]

theorem kept (j : S k) : (v.e (axes k d j).val).val = profileSlot v.s (I k) v.count j :=
  profile_equiv_kept v.s d v.count v.side_count j

theorem kept_end (j : S k) : (v.e (axes k d j).val).val = profileSlot v.t (I k) v.count' j := by
  rw [v.kept]
  exact Subtype.ext (IdealSlot.mode_label (k := k) v.s v.t v.count v.count' v.step.1 v.same j)

theorem slot_start (j : S k) : v.row (axes k d j).val = v.x j := by
  unfold row
  rw [v.kept]
  rfl

theorem slot_end (j : S k) : Gluing.slot (v.F (o.time v.s)) (axes k d j).val = v.y j := by
  let i := v.e (axes k d j).val
  have hne : i.val ≠ markMode v.t := by
    rw [show i.val = _ from v.kept_end j]
    exact fun h => profileSlot_ne_omitted (I k) v.count' j (congrArg Subtype.val h)
  change Gluing.slot (o.arc v.s (o.time v.s)) i.val = _
  rw [o.active _ _ v.step i.val ((mem_activeModes _ _).mp i.property) hne,
      show i.val = _ from v.kept_end j]
  rfl

theorem slot_ideal (j : S k) :
    Gluing.slot (v.G (p.nominal o.x v.s)) (axes k d j).val = nominalMap p k d v.x j := by
  have he : v.e (axes k d j).val = IdealSlot.output v.step v.count' j :=
    Subtype.ext (v.kept_end j)
  rw [v.map_eq]
  change Gluing.slot (ideal o v.s (p.nominal o.x v.s)) (v.e (axes k d j).val) = _
  rw [he]
  exact (IdealSlot.map_eq_of_kind o v.step v.key v.count v.count' j).symm

theorem ideal_rate (j : Axis k) :
    Far.idealRates p.freq B.a v.s (v.e j) = nominalRate p k j := by
  have q : ∀ (l : EdgeTypes.K p.p Bool), l = kind p.p p.tag v.s.1 →
      ∀ (hl : Fintype.card {i : Axis l // i ≠ pair l d 0} = slotCount (edge v.s))
        (i : Axis l), Far.idealRates p.freq B.a v.s
        (profileEquiv v.s (pair l d 0) (inside l d) hl i) = nominalRate p l i := by
    rintro _ rfl hl i
    exact (profile_rates B.ha₀ B.f B.g p.b p.tag v.s d v.chart_eq hl i).symm
  exact q _ v.key v.side_count j

theorem rounded (j : Axis k) :
    |v.ρ j - nominalRate p k j| ≤ B.tol o.J (gen v.s) := by
  rw [← v.ideal_rate, ρ, actualRate, Duhamel.orbit_rate_eq]
  refine (Scale.rounding_tol B.ha₀ o.he o.hR (gen v.s) (v.e j).val.val).trans ?_
  apply mul_le_of_le_one_left (Scale.tol_pos B.ha₀ _ _).le
  have he := Scale.eps_le_one o.J
  linarith only [he, pow_le_of_le_one (Scale.eps_pos o.J).le he (by decide : 3 ≠ 0)]

theorem single (b : ScaleBounds B ε ζ o.J) (hz : ζ ≤ ε) :
    Single B.β (size B) B.D ε v.ρ (nominalRate p k) v.F v.G
      (coefficient o v.s) (nominalCoeff o v.s) (passive o v.s) := by
  have h := single_left o v.s b hz
  refine ⟨h.actual.reindex v.e (fun _ => rfl), h.ideal.reindex v.e v.ideal_rate, ?_,
    fun u hu => (norm_reorder_sub_le v.e ..).trans (h.state u hu), h.passive⟩
  intro i
  rw [← v.ideal_rate]
  exact h.rates (v.e i)

theorem hit (b : ScaleBounds B ε ζ o.J) :
    (v.F (o.time v.s)).1 (pair k d 0) = 0 ∧
    (v.G (p.nominal o.x v.s)).1 (pair k d 0) = 0 ∧
    normal B ≤ nominalRate p k (pair k d 0) * (v.G (p.nominal o.x v.s)).2 (pair k d 0) := by
  have h := crossing o v.step b
  rw [← v.ideal_rate]
  change (actual o v.s (o.time v.s)).1 (v.e (pair k d 0)) = 0 ∧
    (ideal o v.s (p.nominal o.x v.s)).1 (v.e (pair k d 0)) = 0 ∧
    normal B ≤ Far.idealRates p.freq B.a v.s (v.e (pair k d 0)) *
      (ideal o v.s (p.nominal o.x v.s)).2 (v.e (pair k d 0))
  rw [v.target_eq]
  exact ⟨h.hit,h.ideal_hit,h.velocity⟩

end Visit
end Kirchhoff.Gevrey.ReturnCompare
