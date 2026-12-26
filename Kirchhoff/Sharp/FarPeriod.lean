module

public import Kirchhoff.Sharp.FarBlock
public import Kirchhoff.Sharp.FarMeasurements

@[expose] public section

/-!
# Whole periods in a chronological path

The estimates for measured durations and stiffness integrals are converted
to the signed primitive at the end of a block of genuine passive arcs.
-/

noncomputable section
namespace Kirchhoff.Gevrey.FarBlock

open Cascade Cascade.Trial Finset Averaging
open MeanTransfer.Path (cut cut_strictMono)

variable {a J W Z Y M d : ℝ} {L : Shift} {N P j l k : ℕ}
  {w : ℕ → ℕ} {U : ℕ → Arc}

def last (w : ℕ → ℕ) (P j : ℕ) := cut w (j+P) - cut w j - 1

def piece (w : ℕ → ℕ) (U : ℕ → Arc) (j : ℕ) (k : ℕ) := U (cut w j+k)

def elapsed (U : ℕ → Arc) (k : ℕ) : ℝ := (U k).T

def integral (U : ℕ → Arc) (k : ℕ) : ℝ := (U k).T * (U k).mean

/-- All quantities in this condition are in edge time. -/
def InUnits (a Y : ℝ) (N : ℕ) (w : ℕ → ℕ) (U : ℕ → Arc) : Prop :=
  ∀ e < 4*N, ∀ i < Trial.length w e, (U (offset w e+i)).ρ = rate a Y e

theorem last_eq (w : ℕ → ℕ) (hP : 0 < P) (j : ℕ) :
    cut w j + last w P j + 1 = cut w (j+P) := by
  have := cut_strictMono w (show j < j+P by omega)
  unfold last
  omega

theorem last_valid (hP : 0 < P) (hj : j+P ≤ N) (hk : k ≤ last w P j) :
    cut w j + k < cut w N := by
  have := last_eq w hP j
  apply lt_of_lt_of_le _ ((cut_strictMono w).monotone hj)
  omega

theorem period_sum (w : ℕ → ℕ) (F : ℕ → ℝ) (hP : 0 < P) (j : ℕ) :
    (∑ k ∈ range (last w P j+1), F (cut w j+k)) =
      ∑ r ∈ range (4*P), ∑ i ∈ range (Trial.length w (4*j+r)), F (offset w (4*j+r)+i) := by
  let z := fun m => ∑ k ∈ range (offset w m), F k
  have hz (m : ℕ) : (∑ i ∈ range (Trial.length w m), F (offset w m+i)) = z (m+1)-z m := by
    unfold z
    rw [offset_succ, sum_range_add, add_sub_cancel_left]
  simp_rw [hz]
  rw [show (∑ r ∈ range (4*P), (z (4*j+r+1) - z (4*j+r))) =
    z (4*j+4*P) - z (4*j) by
      simpa only [Nat.add_assoc, Nat.add_zero] using sum_range_sub (fun r => z (4*j+r)) (4*P)]
  have he : cut w j + (last w P j + 1) = offset w (4*j+4*P) := by
    rw [← Nat.add_assoc, last_eq w hP, cut, Nat.mul_add]
  unfold z
  rw [← he]
  unfold cut
  conv_rhs => rw [sum_range_add, add_sub_cancel_left]

theorem InUnits.sum_eq (hu : InUnits a Y N w U) (F : ℕ → ℝ) (hP : 0 < P) (hj : j+P ≤ N) :
    (∑ k ∈ range (last w P j+1), (U (cut w j+k)).ρ * F (cut w j+k)) =
      observed a Y w F P j := by
  rw [period_sum w (fun k => (U k).ρ * F k) hP j]
  apply sum_congr rfl
  intro r hr
  have he : 4*j+r < 4*N := by have := mem_range.mp hr; omega
  rw [observedEdge, Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [hu _ he _ (mem_range.mp hi)]

theorem InUnits.time_eq (hu : InUnits a Y N w U) (hP : 0 < P) (hj : j+P ≤ N) :
    blockTime (piece w U j) (last w P j+1) = observed a Y w (elapsed U) P j :=
  hu.sum_eq (elapsed U) hP hj

theorem InUnits.offset_eq (hu : InUnits a Y N w U) (b : ℝ) (hP : 0 < P) (hj : j+P ≤ N) :
    blockOffset (piece w U j) b (last w P j+1) =
      b * observed a Y w (elapsed U) P j - observed a Y w (integral U) P j := by
  rw [← hu.time_eq hP hj, ← hu.sum_eq (integral U) hP hj,
    blockTime, Finset.mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold piece integral
  ring

theorem InUnits.time_le (hu : InUnits a Y N w U) (hc : Clock a J W Z Y L N l w)
    (hr : Readings N w (elapsed U) (integral U) M d) (hl : l ≤ j)
    (hP : 0 < P) (hj : j+P ≤ N) :
    blockTime (piece w U j) (last w P j+1) ≤ timeFactor a W Z M P * (J^2 * a^l * L.w j) := by
  rw [hu.time_eq hP hj]
  exact hc.observed_time hr hl hP hj

theorem InUnits.offset_le (hu : InUnits a Y N w U) (hc : Clock a J W Z Y L N l w)
    (hr : Readings N w (elapsed U) (integral U) M d) (hl : l ≤ j)
    (hP : 0 < P) (hj : j+P ≤ N) :
    |blockOffset (piece w U j) (reference a w (elapsed U) (integral U) P j) (last w P j+1)| ≤
      (M+1) * costFactor a W Z M P * fluctuation a J L l P j := by
  rw [hu.offset_eq _ hP hj]
  exact hc.observed_offset hr hl hP hj

/-- A path with the measured coefficient. Only the propagated passive
vector must match at joins. -/
structure Connected (M : ℝ) (N : ℕ) (w : ℕ → ℕ) (U : ℕ → Arc) : Prop where
  valid : ∀ k < cut w N, Arc.Valid M (U k)
  join : ∀ k, k+1 < cut w N → (U k).x (U k).T = (U (k+1)).x 0 ∧
    (U k).v (U k).T = (U (k+1)).v 0

theorem Connected.chain (h : Connected M N w U) (hP : 0 < P) (hj : j+P ≤ N) :
    Chain M (piece w U j) (last w P j) := by
  refine ⟨fun k hk => h.valid _ (last_valid hP hj hk), ?_⟩
  intro k hk
  exact h.join _ (last_valid (k := k+1) hP hj hk)

theorem Connected.link (h : Connected M N w U) (hP : 0 < P) (hj : j+P < N) (b : ℝ) :
    (piece w U j (last w P j)).E b (piece w U j (last w P j)).T =
      (piece w U (j+P) 0).E b 0 := by
  have hx := h.join (cut w j + last w P j) (by rw [last_eq w hP]; exact cut_strictMono w hj)
  unfold piece Arc.E
  rw [hx.1, hx.2, last_eq w hP, Nat.add_zero]

end Kirchhoff.Gevrey.FarBlock

#print axioms Kirchhoff.Gevrey.FarBlock.InUnits.offset_le
#print axioms Kirchhoff.Gevrey.FarBlock.Connected.link
