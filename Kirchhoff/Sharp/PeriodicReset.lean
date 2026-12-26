module

public import Kirchhoff.Cascade.SignLifts

@[expose] public section

/-!
# Periodicity after the first two switching edges

In phase zero the first arriving sign uses the newly inserted slot. In
phase two the second sign uses that slot. After these two resets neither
coordinate depends on the incoming sign before the switching cycle.
-/

noncomputable section
namespace Kirchhoff.Cascade.SignLifts

open Factors

/-- The incoming pair is reset by the third edge. This identity does
not need the unit-sign or positive-section hypotheses. -/
theorem mark_reset (v : Fin 4 → Bool → Fin 2 → ℝ) (m : ℕ) (hm : 3 ≤ m) :
    mark (fun i => v (Fin.ofNat 4 i)) (m+4) =
      mark (fun i => v (Fin.ofNat 4 i)) m := by
  induction m, hm using Nat.le_induction with
  | base =>
    funext i
    fin_cases i <;> rfl
  | succ m _ ih =>
    have he : Fin.ofNat 4 (m+4) = Fin.ofNat 4 m := Fin.ext (Nat.add_mod_right _ _)
    let w : Convention := fun i => v (Fin.ofNat 4 i)
    let next (u : Fin 2 → ℝ) (k : Fin 4) :=
      (extend (u * v k false) ∘ embedPair true k) * v k true
    rw [Nat.succ_add]
    change next (mark w (m+4)) (Fin.ofNat 4 (m+4)) = next (mark w m) (Fin.ofNat 4 m)
    exact congrArg₂ next ih he

theorem edge_reset (v : Fin 4 → Bool → Fin 2 → ℝ) (p m : ℕ) (hm : 3 ≤ m) :
    edge (fun i => v (Fin.ofNat 4 i)) (m+4*p) =
      edge (fun i => v (Fin.ofNat 4 i)) m := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    set n := m + 4*p
    have he : Fin.ofNat 4 (n+4) = Fin.ofNat 4 n := Fin.ext (Nat.add_mod_right _ _)
    rw [← ih, edge, edge, mark_reset v n (by omega), he]

#print axioms edge_reset

end Kirchhoff.Cascade.SignLifts
