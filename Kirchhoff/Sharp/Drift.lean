module

public import Kirchhoff.Sharp.DriftWithin
public import Kirchhoff.Sharp.DriftWeight
public import Kirchhoff.Gevrey.ScaleWindow

@[expose] public section

/-!
# Passive fields across a bounded number of generations

The first component is the passive position sum entering the coefficient.
The second is the passive kinetic sum entering the energy lift. The estimates
hold throughout the trial class, before the radial correction has been
removed. In particular no passive propagation equation at a join is needed.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Drift

open Cascade Trial Filter
open ArcStability (passiveX passiveV)

variable {B : Box} {K : ℕ} {p : Pattern B K}

/-- The passive field used in the restored active equations. -/
def state (o : Orbit p) (s : Node o.N o.w) : ℝ × ℝ :=
  (passiveX o s, passiveV o s)

/-- The field restricted to generations strictly older than the current edge. -/
def old (o : Orbit p) (s : Node o.N o.w) : ℝ × ℝ :=
  (oldAt (gen s) Prod.fst (o.x s), oldAt (gen s) Prod.snd (o.x s))

theorem eventually_high (p : Pattern B K) :
    ∀ᶠ o in Orbit.large p, ∀ g : ℕ, ∀ I : Finset (Mode o.N),
      (∀ i ∈ I, g ≤ i.val.1) →
      (∑ i ∈ I, B.rad o.J i.val.1 ^ 2) ≤ B.tol o.J g := by
  filter_upwards [(Orbit.tendsto_J p).eventually
    (Scale.eventually_high B.ha B.hshift B.hratio B.hr zero_lt_one)] with o h g I hi
  exact (h I g hi).trans_eq (one_mul _)

theorem eventually_old_error (p : Pattern B K) :
    ∀ᶠ o in Orbit.large p, ∀ s : Node o.N o.w,
      ‖state o s - old o s‖ ≤ B.tol o.J (gen s) := by
  filter_upwards [eventually_high p] with o hh s
  rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le
    (low_part o.mem Prod.fst (fun z => (Duhamel.coords z).1) (s := s) le_rfl (hh (gen s)))
    (low_part o.mem Prod.snd (fun z => (Duhamel.coords z).2) (s := s) le_rfl (hh (gen s)))

/-- Adjacent rows are controlled by the slow trial constraint, and a seam
by removing the high labels on both sides of its common threshold. -/
theorem eventually_rows (p : Pattern B K) :
    ∀ᶠ o in Orbit.large p, Rows (passiveX o) (B.tol o.J) B.shift.w ∧
      Rows (passiveV o) (B.tol o.J) B.shift.w := by
  filter_upwards [eventually_high p,
    (Orbit.tendsto_J p).eventually (Duhamel.eventually_orbit_moments B zero_lt_one),
    (Orbit.tendsto_J p).eventually (Scale.eventually_waits B.ha B.hshift B.hratio K),
    (Orbit.tendsto_J p).eventually (eventually_edge_cost B.ha B.hshift B.hratio)]
      with o hh hm hw he
  have htol (g : ℕ) : 0 ≤ B.tol o.J g := (Scale.tol_pos B.ha₀ o.J g).le
  have hcost (m : ℕ) := he o.w m ((hw o.w o.hw).steps m)
  refine ⟨⟨htol, B.shift.decreasing, hcost, ?_, ?_⟩,
    ⟨htol, B.shift.decreasing, hcost, ?_, ?_⟩⟩
  · intro s t hst
    exact (Duhamel.orbit_consecutive hm o rfl s t hst).position.trans_eq (one_mul _)
  · intro s t hst
    exact join_change o.mem Prod.fst (fun z => (Duhamel.coords z).1) hst (hh (gen s))
  · intro s t hst
    exact (Duhamel.orbit_consecutive hm o rfl s t hst).velocity.trans_eq (one_mul _)
  · intro s t hst
    exact join_change o.mem Prod.snd (fun z => (Duhamel.coords z).2) hst (hh (gen s))

/-- Uniform comparison for arbitrary row positions, including the two
opposite orders of edges within a single generation. -/
theorem eventually_passive (p : Pattern B K) (P : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ o in Orbit.large p,
      ∀ s t : Node o.N o.w, gen s ≤ gen t → gen t ≤ gen s + P →
        |passiveX o s - passiveX o t| ≤ C * B.shift.w (gen s) ∧
        |passiveV o s - passiveV o t| ≤ C * B.shift.w (gen s) := by
  refine ⟨blockCost P, blockCost_pos P, ?_⟩
  filter_upwards [eventually_rows p] with o h s t hst hP
  exact ⟨h.1.block P hst hP, h.2.block P hst hP⟩

theorem eventually_passive_sum (p : Pattern B K) (P : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ o in Orbit.large p,
      ∀ s t : Node o.N o.w, gen s ≤ gen t → gen t ≤ gen s + P →
        |passiveX o s - passiveX o t| + |passiveV o s - passiveV o t| ≤
          C * B.shift.w (gen s) := by
  obtain ⟨C, hC, h⟩ := eventually_passive p P
  refine ⟨C + C, by positivity, ?_⟩
  filter_upwards [h] with o ho s t hst hP
  rw [add_mul]
  exact add_le_add (ho s t hst hP).1 (ho s t hst hP).2

theorem eventually_tol (p : Pattern B K) :
    ∀ᶠ o in Orbit.large p, ∀ g : ℕ, B.tol o.J g ≤ B.shift.w g :=
  (Orbit.tendsto_J p).eventually (eventually_tol_weight B.ha B.hshift B.hratio)

/-- The strictly old field itself obeys the same block estimate. -/
theorem eventually_old (p : Pattern B K) (P : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ o in Orbit.large p,
      ∀ s t : Node o.N o.w, gen s ≤ gen t → gen t ≤ gen s + P →
        ‖old o s - old o t‖ ≤ C * B.shift.w (gen s) := by
  obtain ⟨C, hC, h⟩ := eventually_passive p P
  refine ⟨C + 2, by positivity, ?_⟩
  filter_upwards [h, eventually_old_error p, eventually_tol p] with o ho he hd s t hst hP
  have hs : ‖old o s - state o s‖ ≤ B.shift.w (gen s) := by
    rw [norm_sub_rev]
    exact (he s).trans (hd _)
  have ht := (he t).trans ((hd _).trans (B.shift.decreasing hst))
  have hmid : ‖state o s - state o t‖ ≤ C * B.shift.w (gen s) := by
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (ho s t hst hP).1 (ho s t hst hP).2
  apply (norm_sub_le_norm_sub_add_norm_sub _ (state o s) _).trans
  apply (add_le_add hs ((norm_sub_le_norm_sub_add_norm_sub _ (state o t) _).trans
    (add_le_add hmid ht))).trans_eq
  ring

#print axioms generation_cost
#print axioms eventually_passive
#print axioms eventually_passive_sum
#print axioms eventually_old

end Kirchhoff.Gevrey.Drift
