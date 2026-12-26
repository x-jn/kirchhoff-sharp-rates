module

public import Kirchhoff.Sharp.PeriodicOrbit
public import Kirchhoff.Sharp.Drift
public import Kirchhoff.Sharp.ReturnCompare
public import Kirchhoff.Gevrey.StationaryOrbit

@[expose] public section

/-!
# Recurrence of the measured durations and stiffness integrals

The old passive field is compared across the entire period. On the deep
parts, the return displacement and the field difference control both
observables. The active displacements have bounded total sum on each
half by stationarity, before either radius cutoff is removed.
-/

noncomputable section
namespace Kirchhoff.Gevrey.FarBlock

open Cascade Trial Filter
open Stationary (atNode activeCost)

variable {B : Box} {K : ℕ}

theorem recurrence (p : Pattern B K)
    (ht : ∀ m, 4 ≤ m → p.tag (m + 4*p.p) = p.tag m) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ o in Orbit.large p,
      Recurrent p.p o.N o.w (fun k => (o.observedArcs k).T)
        (fun k => (o.observedArcs k).T * o.stepMean k) (amplitude B.a B.shift) A := by
  obtain ⟨C, hC, D, hpairs⟩ := ReturnCompare.pairs p
  obtain ⟨P, hP, hdrift⟩ := Drift.eventually_passive_sum p p.p
  apply recurrence_of_deep (D := D) ht (Stationary.stationarity p).2.1 hC hP
  filter_upwards [hpairs, hdrift] with o hp hd
  intro e f out i j hk hval hi hj hi' hj' integral
  let s := atNode o.w e out i
  let t := atNode o.w e out (i+1)
  let u := atNode o.w f out j
  let v := atNode o.w f out (j+1)
  have h₁ : gen s = e.val/4 := rfl
  have h₂ : gen u = f.val/4 := rfl
  have hfield := hd s u (by rw [h₁,h₂,hval]; omega) (by rw [h₁,h₂,hval]; omega)
  rw [h₁] at hfield
  have hcost : ReturnCompare.error o s t u v ≤
      activeCost o s t + activeCost o u v + P * B.shift.w (e.val/4) := by
    unfold ReturnCompare.error
    linarith only [hfield]
  have bound := hp e f out i j hk hi hj hi' hj'
  apply le_trans _ (mul_le_mul_of_nonneg_left hcost hC)
  cases integral
  · exact bound.1
  · exact bound.2

#print axioms recurrence

end Kirchhoff.Gevrey.FarBlock
