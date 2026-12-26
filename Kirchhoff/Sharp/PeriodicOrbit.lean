module

public import Kirchhoff.Sharp.PeriodicCost
public import Kirchhoff.Sharp.PeriodicSigns
public import Kirchhoff.Gevrey.MeanTransferMeans

@[expose] public section

/-!
# Periodic comparison on the actual capped table

Both the duration and its product with the measured stiffness mean use
the time unit of their edge. The edge and its translate by a full period
have the same signed type. The central flight is absent from each mean.
-/

noncomputable section
namespace Kirchhoff.Gevrey.FarBlock

open Cascade Trial Filter
open Stationary (mark atNode activeCost)
open MeanTransfer.Means (M₀)

variable {B : Box} {K : ℕ} {p : Pattern B K} {o : Orbit p}
  {C P V : ℝ} {D : ℕ}

def entry (o : Orbit p) (integral : Bool) (k : ℕ) : ℝ :=
  if integral then (o.observedArcs k).T * o.stepMean k else (o.observedArcs k).T

def row (o : Orbit p) (integral : Bool) (s : Node o.N o.w) : ℝ :=
  if integral then o.time s * o.stepMean (stamp s) else o.time s

def sizeBound (B : Box) : ℝ := B.D * (M₀ B + 1)

theorem sizeBound_nonneg (B : Box) : 0 ≤ sizeBound B :=
  mul_nonneg B.hD.le (add_nonneg (MeanTransfer.Means.M₀_nonneg B) zero_le_one)

theorem entry_at (o : Orbit p) (integral : Bool) (e : Fin (4*o.N)) (out : Bool)
    {i : ℕ} (hi : i < o.w (mark e out)) :
    entry o integral (start o.w e.val out + i) = row o integral (atNode o.w e out i) := by
  have hs : stamp (atNode o.w e out i) = start o.w e.val out + i :=
    MeanTransfer.Means.stamp_at hi.le
  rw [← hs]
  have hh : (o.observedArcs (stamp (atNode o.w e out i))).T =
      o.time (atNode o.w e out i) := by
    rw [Orbit.observedArcs, MeanTransfer.Fixed.arcs_step _ _ _ (Stationary.step_at hi)]
  rw [entry, row, hh]

theorem entry_bound (o : Orbit p) (integral : Bool) (e : Fin (4*o.N)) (out : Bool)
    (i : ℕ) (hi : i < o.w (mark e out)) :
    |entry o integral (start o.w e.val out + i)| ≤ sizeBound B := by
  rw [entry_at o integral e out hi, row, sizeBound]
  have ht := (o.short.flight _ _ (Stationary.step_at hi)).duration
  have hp := (half_pos B.hd).le.trans ht.1
  cases integral
  · rw [ite_eq_right (by decide : ¬ false = true), abs_of_nonneg hp]
    exact ht.2.trans (le_mul_of_one_le_right B.hD.le (le_add_of_nonneg_left
      (MeanTransfer.Means.M₀_nonneg B)))
  · rw [ite_eq_left rfl, abs_mul, abs_of_nonneg hp]
    exact mul_le_mul ht.2 ((MeanTransfer.Means.mean_bound o _).trans
      (le_add_of_nonneg_right zero_le_one)) (abs_nonneg _) B.hD.le

/-- Both actual counts dominate the lower geometric bound of the earlier
generation. This includes an incoming half from the following generation. -/
theorem count_lower (o : Orbit p) (hJ : 1 ≤ o.J) (e : Fin (4*o.N)) (out : Bool)
    (l : ℕ) (hl : l ≤ e.val / 4) :
    (B.a * B.shift.d)^l ≤ (o.w (mark e out) : ℝ) := by
  have hh := hl.trans (Stationary.mark_range e out).1
  have hJ' : (1 : ℝ) ≤ o.J := by exact_mod_cast hJ
  refine le_trans ?_ (Nat.cast_le.mpr (Finset.mem_Icc.mp (o.hw (mark e out))).1)
  rw [Box.base, Scale.cast_base]
  apply le_trans _ (Scale.H_ratio_lower B.ha B.hshift _ _)
  exact (pow_le_pow_right₀ B.hratio.le hh).trans (le_mul_of_one_le_left
    (pow_nonneg (zero_le_one.trans B.hratio.le) _) (one_le_pow₀ hJ'))

/-- The paired estimate on the two deep parts of each signed half-stay.
The scalar P bounds the old-field difference in units of the schedule. -/
def Deep (o : Orbit p) (C P : ℝ) (D : ℕ) : Prop :=
  ∀ (e f : Fin (4*o.N)) (out : Bool) (i j : ℕ),
    EdgeTypes.kind p.p p.tag e = EdgeTypes.kind p.p p.tag f →
    f.val = e.val + 4*p.p →
    i < o.w (mark e out) → j < o.w (mark f out) →
    D ≤ Trial.depth (atNode o.w e out i) → D ≤ Trial.depth (atNode o.w f out j) →
    ∀ integral : Bool,
    |row o integral (atNode o.w e out i) - row o integral (atNode o.w f out j)| ≤ C *
      (activeCost o (atNode o.w e out i) (atNode o.w e out (i+1)) +
       activeCost o (atNode o.w f out j) (atNode o.w f out (j+1)) +
       P * B.shift.w (e.val/4))

theorem Deep.half (hd : Deep o C P D)
    (ht : ∀ m, 4 ≤ m → p.tag (m + 4*p.p) = p.tag m)
    (hC : 0 ≤ C) (hP : 0 ≤ P) (hV : 0 ≤ V) (hJ : 1 ≤ o.J)
    (hv : MeanTransfer.Means.Internal o V) (integral : Bool)
    (m : ℕ) (hm : 4 ≤ m) (hm' : m + 4*p.p < 4*o.N) (out : Bool) :
    |halfMean o.w (entry o integral) m out -
      halfMean o.w (entry o integral) (m+4*p.p) out| ≤
      meanFactor (sizeBound B) C P V D * amplitude B.a B.shift (m/4) := by
  let e : Fin (4*o.N) := ⟨m, by omega⟩
  let f : Fin (4*o.N) := ⟨m+4*p.p, hm'⟩
  have hk := EdgeTypes.kind_periodic ht e f hm rfl
  have he := count_lower o hJ e out (m/4) le_rfl
  have hf := count_lower o hJ f out (m/4) (Nat.div_le_div_right (Nat.le_add_right ..))
  unfold halfMean
  refine mean_difference (out := out) (D := D) B.hratio he hf (sizeBound_nonneg B)
    hC hP hV (hv e out) (hv f out) (fun _ => Stationary.activeCost_nonneg ..)
    (fun _ => Stationary.activeCost_nonneg ..) (entry_bound o integral e out)
    (entry_bound o integral f out) ?_
  intro i hi j hj hi' hj'
  have h₁ : D ≤ Trial.depth (atNode o.w e out i) := by
    rw [Stationary.depth_at hi.le]
    exact hi'
  have h₂ : D ≤ Trial.depth (atNode o.w f out j) := by
    rw [Stationary.depth_at hj.le]
    exact hj'
  change |entry o integral (start o.w e.val out + i) -
      entry o integral (start o.w f.val out + j)| ≤ _
  rw [entry_at o integral e out hi, entry_at o integral f out hj]
  exact hd e f out i j hk rfl hi hj h₁ h₂ integral

theorem Deep.recurrent (hd : Deep o C P D)
    (ht : ∀ m, 4 ≤ m → p.tag (m + 4*p.p) = p.tag m)
    (hC : 0 ≤ C) (hP : 0 ≤ P) (hV : 0 ≤ V) (hJ : 1 ≤ o.J)
    (hv : MeanTransfer.Means.Internal o V) :
    Recurrent p.p o.N o.w (fun k => (o.observedArcs k).T)
      (fun k => (o.observedArcs k).T * o.stepMean k) (amplitude B.a B.shift)
      (meanFactor (sizeBound B) C P V D) :=
  ⟨hd.half ht hC hP hV hJ hv false, hd.half ht hC hP hV hJ hv true⟩

/-- The recurrence is proved for the observed table, including every
cutoff, every admissible count and every admissible integer dilation. -/
theorem recurrence_of_deep
    (ht : ∀ m, 4 ≤ m → p.tag (m + 4*p.p) = p.tag m)
    (htv : Stationary.BoundedTV p) (hC : 0 ≤ C) (hP : 0 ≤ P)
    (hd : ∀ᶠ o in Orbit.large p, Deep o C P D) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ o in Orbit.large p,
      Recurrent p.p o.N o.w (fun k => (o.observedArcs k).T)
        (fun k => (o.observedArcs k).T * o.stepMean k) (amplitude B.a B.shift) A := by
  obtain ⟨V, hV, hv⟩ := htv
  refine ⟨_, meanFactor_nonneg (sizeBound_nonneg B) hC hP hV D, ?_⟩
  filter_upwards [hd,hv,(Orbit.tendsto_J p).eventually (eventually_ge_atTop 1)] with o h h' hJ
  exact h.recurrent ht hC hP hV hJ h'

#print axioms count_lower
#print axioms recurrence_of_deep

end Kirchhoff.Gevrey.FarBlock
