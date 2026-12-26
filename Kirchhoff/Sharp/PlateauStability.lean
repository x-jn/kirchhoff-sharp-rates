module

public import Kirchhoff.Sharp.PlateauSquare
public import Kirchhoff.Sharp.DilationStability

@[expose] public section

/-!
# Unbounded amplification of fixed errors under inversion

This positive Lipschitz weight has a finite clock and an unstable
ordinary inverse, despite strict growth at every dilation.
-/

noncomputable section
namespace Kirchhoff.Sharp.Plateau

open Filter Set _root_.Kirchhoff.Sharp.Dilation
open scoped Topology

theorem no_upper : ¬∃ b D X, Upper weight b D X := by
  rintro ⟨b,D,X,H⟩
  have hs : 1 < Real.sqrt b := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one H.base
  apply not_admissible
  exact Dilation.admissible H.base hs H.gap H.start (fun _ => weight_pos)
    weight_strict.monotoneOn fun x hx =>
      ⟨(dilation (H.start.trans_le hx) H.base.le).1,H.bound x hx⟩

theorem finite_tail : FiniteTail weight 1 :=
  ⟨zero_lt_one,weight_pos zero_lt_one,
    weight_strict.monotoneOn.mono (Ici_subset_Ioi.mpr zero_lt_one),integrable⟩

theorem unstable {A : ℝ} (hA : 1 < A) :
    ∃ᶠ h in 𝓝[>] (0:ℝ), A * tailInverse weight 1 h < tailInverse weight 1 (h/2) := by
  intro hs
  exact no_upper (finite_tail.stable_iff.mp ⟨A,hA,hs.mono fun _ h => le_of_not_gt h⟩)

theorem no_local_bound {C : ℝ} (hC : 0 < C) :
    ∃ᶠ x in atTop, C * (weight x / x) < continuousTail weight x := by
  intro hs
  exact no_upper (finite_tail.local_iff.mp ⟨C,hC,hs.mono fun _ h => le_of_not_gt h⟩)

#print axioms no_upper
#print axioms unstable
#print axioms no_local_bound

end Kirchhoff.Sharp.Plateau
