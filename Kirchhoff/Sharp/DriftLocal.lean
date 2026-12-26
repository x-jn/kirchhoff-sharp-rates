module

public import Kirchhoff.Gevrey.DuhamelTrial

@[expose] public section

/-!
# Passive energy changes on an arc and at a join

The short-arc propagator is bounded independently of frequency, while its
increment from the identity contains a factor of the frequency. Across a
join the two lists of passive modes can differ. The modes older than the
earlier generation are common to the lists and have identical stored values.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Drift

open Cascade Trial Set
open Cascade.Gluing (Pair)
open Cascade.PassiveTransfer (transfer transfer_self)
open Duhamel (growth)

def squareCost (M T : ℝ) : ℝ :=
  2 * growth M T * (M * growth M T * T)

theorem squareCost_nonneg {M T : ℝ} (hM : 0 < M) (hT : 0 ≤ T) :
    0 ≤ squareCost M T := by
  have := Duhamel.growth_nonneg M T
  unfold squareCost
  positivity

theorem square_change {M T ρ u R : ℝ} {c : ℝ → ℝ} {z : Pair}
    (hc : Duhamel.Control M T c) (hρ : 0 ≤ ρ) (hz : ‖z‖ ≤ R) (hu : u ∈ Icc 0 T) :
    |(transfer c ρ 0 u z).1 ^ 2 - z.1 ^ 2| ≤ squareCost M T * ρ * R ^ 2 := by
  have h₀ := left_mem_Icc.mpr hc.time
  have hg := Duhamel.growth_nonneg M T
  have hm := hc.pos
  have hR := (norm_nonneg _).trans hz
  have hv (t : ℝ) (ht : t ∈ Icc 0 T) :
      |(transfer c ρ 0 t z).1| ≤ growth M T * R :=
    (Duhamel.coords _).1.trans ((hc.apply_bound ρ h₀ ht z).trans
      (mul_le_mul_of_nonneg_left hz hg))
  have hz' := hv 0 h₀
  rw [transfer_self hc.continuous] at hz'
  apply (Freeze.abs_sq_sub_bound (hv u hu) hz').trans
  have hd := hc.stop_diff hρ h₀ hu h₀
  rw [transfer_self hc.continuous, sub_zero, abs_of_nonneg hu.1] at hd
  have hdt := hd.trans (mul_le_mul_of_nonneg_left hu.2 (by positivity))
  let A := transfer c ρ 0 u - 1
  have hΔ := (Duhamel.coords (A z)).1.trans ((A.le_opNorm z).trans
    (mul_le_mul hdt hz (norm_nonneg _) ((norm_nonneg _).trans hdt)))
  apply (mul_le_mul_of_nonneg_left hΔ (by positivity : 0 ≤ 2 * (growth M T * R))).trans_eq
  unfold squareCost
  ring

variable {N : ℕ} {w : ℕ → ℕ} {x : Table N w Pair} {D : Data N w Pair}
  {s t : Node N w} {g : ℕ} {δ : ℝ}

/-- All retained labels of generation strictly less than the specified one. -/
def low (N g : ℕ) : Finset (Mode N) :=
  Finset.univ.filter fun i => i.val.1 < g

@[simp] theorem mem_low {i : Mode N} : i ∈ low N g ↔ i.val.1 < g := by
  simp [low]

/-- The sum with a fixed threshold, independent of the current active set. -/
def oldAt (g : ℕ) (P : Pair → ℝ) (x : Mode N → Pair) : ℝ :=
  ∑ i ∈ low N g, P (x i) ^ 2

/-- The sum with the current passive set. -/
def reading (P : Pair → ℝ) (x : Table N w Pair) (s : Node N w) : ℝ :=
  ∑ i ∈ (activeModes s)ᶜ, P (x s i) ^ 2

/-- The passive sum at an arbitrary time in the common window, compared
with the corresponding initial sum. The comparison uses a single arc. -/
theorem position_change {M T u β E a U : ℝ} {ω : Mode N → ℝ} {σ : ℕ → ℝ}
    (hx : x ∈ D.box) (hc : Duhamel.Control M T (Duhamel.profile β E ω σ x s))
    (hr : ∀ i : Mode N, 0 ≤ rates ω σ s i ∧
      rates ω σ s i ≤ U * (a ^ i.val.1 / a ^ gen s)) (hu : u ∈ Icc 0 T) :
    |Duhamel.positions β E ω σ x s u - reading Prod.fst x s| ≤
      squareCost M T * U * ∑ i ∈ (activeModes s)ᶜ,
        (a ^ i.val.1 / a ^ gen s) * D.R i.val.1 ^ 2 := by
  have hC := squareCost_nonneg hc.pos hc.time
  unfold Duhamel.positions reading
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  refine Finset.sum_le_sum fun i hi => ?_
  have hpass := Finset.mem_compl.mp hi
  have hz := D.passive hx s i (fun h => hpass ((mem_activeModes s i).mpr h))
  change |(Gluing.slot (Trial.ArcTable.fixedArc β E ω σ x s u) i).1 ^ 2 -
    (x s i).1 ^ 2| ≤ _
  rw [← Duhamel.passive_slot β E ω σ x s u hpass]
  apply (square_change hc (hr i).1 hz hu).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hr i).2 hC)
    (sq_nonneg _)).trans_eq
  ring

/-- Uniform tail estimate on any passive list whose old labels include
all generations below the given threshold. -/
theorem low_part (hx : x ∈ D.box) (P : Pair → ℝ) (hP : ∀ z, |P z| ≤ ‖z‖)
    (hs : g ≤ gen s)
    (hh : ∀ I : Finset (Mode N), (∀ i ∈ I, g ≤ i.val.1) →
      (∑ i ∈ I, D.R i.val.1 ^ 2) ≤ δ) :
    |reading P x s - oldAt g P (x s)| ≤ δ := by
  have hsub : low N g ⊆ (activeModes s)ᶜ := by
    intro i hi
    exact Finset.mem_compl.mpr fun h =>
      slow_inactive ((mem_low.mp hi).trans_le hs) ((mem_activeModes s i).mp h)
  unfold reading oldAt
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right,
    abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine le_trans (Finset.sum_le_sum ?_) (hh _ ?_)
  · intro i hi
    have hp := Finset.mem_compl.mp (Finset.mem_sdiff.mp hi).1
    have hr := D.passive hx s i (fun h => hp ((mem_activeModes s i).mpr h))
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ((hP _).trans hr) 2
  · intro i hi
    exact le_of_not_gt fun h => (Finset.mem_sdiff.mp hi).2 (mem_low.mpr h)

/-- Neither passive matching nor an additional row is used at a seam. -/
theorem join_change (hx : x ∈ D.box) (P : Pair → ℝ) (hP : ∀ z, |P z| ≤ ‖z‖)
    (hst : Join s t)
    (hh : ∀ I : Finset (Mode N), (∀ i ∈ I, gen s ≤ i.val.1) →
      (∑ i ∈ I, D.R i.val.1 ^ 2) ≤ δ) :
    |reading P x s - reading P x t| ≤ 2 * δ := by
  have hg : gen s ≤ gen t := Nat.div_le_div_right (by rw [hst.1]; omega)
  have hs := low_part hx P hP (s := s) le_rfl hh
  have ht := low_part hx P hP hg hh
  rw [← hx.2.2.2 s t hst, abs_sub_comm] at ht
  rw [two_mul]
  exact (abs_sub_le ..).trans (add_le_add hs ht)

end Kirchhoff.Gevrey.Drift
