module

public import Kirchhoff.Sharp.FarOrbit
public import Kirchhoff.Sharp.Periodic
public import Kirchhoff.Gevrey.MeanTransferComplete

@[expose] public section

/-!
# The far estimate on a periodic capped orbit

The additional recurrence is proved from the selected itinerary and the
measured orbit. All widths and thresholds precede the choice of a finite
cutoff, a return list or a propagated vector.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Orbit

open Filter Cascade

/-- Bidirectional transfer in both far components of a selected pattern. -/
theorem eventually_square_far (B : Box) :
    ∀ᶠ K : ℕ in atTop, ∀ p : Pattern B K,
      (∀ m, 4 ≤ m → p.tag (m+4*p.p) = p.tag m) → ∀ᶠ o in large p, o.FarBounds := by
  filter_upwards [eventually_square_far_of_means B] with K hK
  intro p ht
  obtain ⟨V,hV,hv⟩ := eventually_meanVariation p
  obtain ⟨C,hC,hc⟩ := FarBlock.recurrence p ht
  filter_upwards [hK p V hV C hC,hv,hc] with o ho hm hrec
  exact ho hm hrec

end Kirchhoff.Gevrey.Orbit

#print axioms Kirchhoff.Gevrey.Orbit.eventually_square_far
