module

public import Kirchhoff.Sharp.PeriodicReset
public import Kirchhoff.Cascade.EdgeSigns

@[expose] public section

/-!
# The selected signed edge types repeat

The lift signs entering the trial family arise from four phase data.
Their order is fixed before the passive frequency scale is chosen.
-/

noncomputable section
namespace Kirchhoff.Cascade.EdgeTypes

theorem tags_periodic (v : Signs) (p m : ℕ) (hm : 4 ≤ m) :
    tags v (m+4*p) = tags v m := by
  unfold tags convention
  rw [SignLifts.edge_reset v p m (by omega)]

theorem kind_periodic {p N : ℕ} [NeZero p] {tag : ℕ → Bool}
    (h : ∀ m, 4 ≤ m → tag (m+4*p) = tag m)
    (e f : Fin (4*N)) (he : 4 ≤ e.val) (hf : f.val = e.val + 4*p) :
    kind p tag e = kind p tag f := by
  unfold kind
  rw [hf]
  exact Prod.ext (residue_period p tag e.val).symm (h e.val he).symm

#print axioms tags_periodic
#print axioms kind_periodic

end Kirchhoff.Cascade.EdgeTypes
