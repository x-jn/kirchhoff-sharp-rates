module

public import Kirchhoff.Sharp.FarFixed
public import Kirchhoff.Gevrey.MeanTransferOrbitJumps

@[expose] public section

/-!
# Lifting the far estimate to a capped orbit

At fixed width the period, the variation of the measured means in one
generation, and the recurrence bound between generations may depend on
the chosen pattern. The width precedes all three choices.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Orbit

open Filter Cascade

/-- The two controls required from the measured flight times and integrals. -/
theorem eventually_square_far_of_means (B : Box) :
    ∀ᶠ K : ℕ in atTop, ∀ p : Pattern B K, ∀ V ≥ (0:ℝ), ∀ C ≥ (0:ℝ),
      ∀ᶠ o in large p, o.MeanVariation V →
        FarBlock.Recurrent p.p o.N o.w (fun k => (o.observedArcs k).T)
          (fun k => (o.observedArcs k).T * o.stepMean k)
          (FarBlock.amplitude B.a B.shift) C → o.FarBounds := by
  filter_upwards [MeanTransfer.Fixed.eventual_square_uniform B (Far.activeMax B.a B.U)]
    with K hK
  intro p V hV C hC
  filter_upwards [(tendsto_J p).eventually (hK p.p (NeZero.pos _) 1 zero_le_one V hV C hC),
    eventually_jumpVariation p] with o ho hj
  intro hm hrec i s t hs ht hf z
  exact ho.move_le o.hw (h := o.he) (time := fun _ => o.time) (x := o.x)
    ⟨o.localControl,hj,hm⟩ hrec i hs ht hf z

end Kirchhoff.Gevrey.Orbit

#print axioms Kirchhoff.Gevrey.Orbit.eventually_square_far_of_means
