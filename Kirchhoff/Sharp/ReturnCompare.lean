module

public import Kirchhoff.Sharp.ReturnCompareClosed
public import Kirchhoff.Sharp.ReturnCompareIntegral
public import Kirchhoff.Sharp.DriftWithin
public import Kirchhoff.Gevrey.MeanTransferMeans

@[expose] public section

/-!
# An estimate for paired returns at unrelated depths

The two physical source rows can have different generation numbers and
different ideal times. We compare the measured duration and the integral
of the true stiffness. The only defects entering the final bound are the
two stored active increments and the two initial passive square-sum
differences. No factor proportional to the length of either half remains.
-/

noncomputable section
namespace Kirchhoff.Gevrey.ReturnCompare

open Cascade Trial Filter Set
open MeanTransfer (Segment)
open MeanTransfer.Means (observation observation_bounded M₀ M₀_nonneg)
open Stationary (atNode mark)

variable {B : Box} {K : ℕ} {p : Pattern B K} {o : Orbit p}
    {k : EdgeTypes.K p.p Bool} {d : Bool} {C E : ℝ}

def integration (B : Box) : ℝ := 1 + (B.D + M₀ B)

theorem integration_one (B : Box) : 1 ≤ integration B :=
  le_add_of_nonneg_right (add_nonneg B.hD.le (M₀_nonneg B))

private theorem integral (o : Orbit p) {s t s' t' : Node o.N o.w}
    (hs : Step s t) (hs' : Step s' t')
    (ht : |o.time s - o.time s'| ≤ E)
    (hc : ∀ u ∈ Icc (0:ℝ) B.D,
      |ArcStability.coefficient o s u - ArcStability.coefficient o s' u| ≤ E) :
    |o.time s * o.stepMean (stamp s) - o.time s' * o.stepMean (stamp s')| ≤
      integration B * E := by
  have hd := (o.short.flight s t hs).duration
  have hv := (o.short.flight s' t' hs').duration
  have h₁ := observation_bounded o hs
  have h₂ := observation_bounded o hs'
  have hclose : Segment.Close (observation o s) (observation o s') E :=
    ⟨ht,fun u hu => hc u ⟨hu.1,((le_min_iff.mp hu.2).1.trans hd.2)⟩⟩
  rw [o.stepMean_eq hs, o.stepMean_eq hs']
  exact (integral_le h₁ h₂ hd.2 hv.2 hclose).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) ((abs_nonneg _).trans ht))

private theorem uniform (p : Pattern B K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ D : ℕ, ∀ᶠ o in Orbit.large p, ∀ {k : EdgeTypes.K p.p Bool}
      {d : Bool} (v w : Visit o k d), D ≤ Trial.depth v.s → D ≤ Trial.depth w.s →
      |o.time v.s - o.time w.s| ≤ C * v.err w ∧
      |o.time v.s * o.stepMean (stamp v.s) - o.time w.s * o.stepMean (stamp w.s)| ≤
        C * v.err w := by
  obtain ⟨M,hM,hinv⟩ := displacement p
  obtain ⟨L,hL,hT⟩ := p.idealTaylor
  have hδ : 0 < 1/(4*M) := by positivity
  obtain ⟨r,hr,hT⟩ := hT _ hδ
  obtain ⟨ε,ζ,a⟩ := ArcStability.accuracy_exists B L hδ
  obtain ⟨D,hD⟩ := (Stationary.eventually_retained p hr).exists
  let A := Visit.factorBound B L M ζ
  have hA : 0 ≤ A := by
    have hζ := a.passive_pos
    have hF := ArcStability.factor_pos B L
    unfold A Visit.factorBound
    positivity
  refine ⟨integration B * A,mul_nonneg (zero_le_one.trans (integration_one B)) hA,D,?_⟩
  filter_upwards [hD,(Orbit.tendsto_J p).eventually a.scales,
    Drift.eventually_within_small p zero_lt_one] with o hn hb hu
  intro k d v w hv hw
  have hi (x) : ‖x‖ ≤ M * ‖x - jacobian p k d x‖ := by
    unfold jacobian
    split
    · exact (hinv k x).2
    · exact (hinv k x).1
  obtain ⟨ht,hc⟩ := v.closed w hM hL.le hi hT a hb hu (v.near (hn _ hv)) (w.near (hn _ hw))
  rw [mul_assoc]
  exact ⟨ht.trans (le_mul_of_one_le_left (mul_nonneg hA (error_nonneg ..)) (integration_one B)),
    integral o v.step w.step ht hc⟩

/-- A common scale threshold and a common depth for all paired returns.
The counts at the two marks, and the positions within them, are free. -/
theorem pairs (p : Pattern B K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ D : ℕ, ∀ᶠ o in Orbit.large p,
      ∀ (e f : Fin (4 * o.N)) (out : Bool) (i j : ℕ),
      EdgeTypes.kind p.p p.tag e = EdgeTypes.kind p.p p.tag f →
      i < o.w (mark e out) → j < o.w (mark f out) →
      D ≤ Trial.depth (atNode o.w e out i) → D ≤ Trial.depth (atNode o.w f out j) →
      let s := atNode o.w e out i
      let t := atNode o.w e out (i+1)
      let s' := atNode o.w f out j
      let t' := atNode o.w f out (j+1)
      |o.time s - o.time s'| ≤ C * error o s t s' t' ∧
      |o.time s * o.stepMean (stamp s) - o.time s' * o.stepMean (stamp s')| ≤
        C * error o s t s' t' := by
  obtain ⟨C,hC,D,h⟩ := uniform p
  refine ⟨C,hC,D,?_⟩
  filter_upwards [h] with o ho e f out i j hk hi hj hs hs'
  exact ho (visit o _ e out i rfl hi) (visit o _ f out j hk hj) hs hs'

#print axioms pairs

end Kirchhoff.Gevrey.ReturnCompare
