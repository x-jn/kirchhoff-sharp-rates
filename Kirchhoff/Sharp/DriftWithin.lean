module

public import Kirchhoff.Sharp.DriftLocal
public import Kirchhoff.Gevrey.ArcStabilityPair

@[expose] public section

/-!
# Freezing the passive position sum on a single trial arc

The propagation estimate has to retain a factor of the relative frequency
of each passive mode. After summation this yields the generation tolerance
uniformly up to the common horizon, even before the passive equations have
been matched between consecutive arcs.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Drift

open Cascade Trial Set Filter
open Duhamel (orbitConstant)
open ArcStability (passive passiveX)

variable {B : Box} {K : ℕ} {p : Pattern B K}

def arcCost (B : Box) : ℝ :=
  squareCost (orbitConstant B) B.D * (3 * B.U / 2)

/-- Summing on the actual passive set, with one power of the relative
frequency and two powers of the trial radius. -/
theorem within_moment (o : Orbit p) (s : Node o.N o.w) {u : ℝ} (hu : u ∈ Icc 0 B.D) :
    |passive o s u - passiveX o s| ≤
      arcCost B * ∑ i ∈ (activeModes s)ᶜ,
        (B.a ^ i.val.1 / B.a ^ gen s) * B.rad o.J i.val.1 ^ 2 := by
  refine position_change (D := o.data) (a := B.a) (U := 3 * B.U / 2)
    o.mem (Duhamel.orbit_control o s) ?_ hu
  intro i
  rw [Duhamel.orbit_rate_eq]
  have h := Duhamel.orbit_rate_bounds o s i.val
  exact ⟨h.1.le, h.2.1⟩

/-- The error is uniformly little-o of the generation tolerance. The
accuracy can be fixed before the orbit and its cutoff are chosen. -/
theorem eventually_within_small (p : Pattern B K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ o in Orbit.large p, ∀ s : Node o.N o.w, ∀ u ∈ Icc (0 : ℝ) B.D,
      |passive o s u - passiveX o s| ≤ δ * B.tol o.J (gen s) := by
  let C := |arcCost B| + 1
  have hC : 0 < C := by unfold C; positivity
  have hbound : arcCost B ≤ C :=
    (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  filter_upwards [(Orbit.tendsto_J p).eventually
    (Scale.eventually_slow B.ha B.hshift B.hratio B.hr (div_pos hδ hC))] with o h s u hu
  have hm := h (activeModes s)ᶜ (gen s)
  have ha := B.ha₀
  apply (within_moment o s hu).trans
  apply (mul_le_mul hbound hm (Finset.sum_nonneg fun i _ =>
    mul_nonneg (by positivity) (sq_nonneg _)) hC.le).trans_eq
  rw [← mul_assoc, mul_div_cancel₀ _ hC.ne']

/-- Uniform freezing estimate at an arbitrary time in the common window. -/
theorem eventually_within (p : Pattern B K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ o in Orbit.large p,
      ∀ s : Node o.N o.w, ∀ u ∈ Icc (0 : ℝ) B.D,
        |passive o s u - passiveX o s| ≤ C * B.tol o.J (gen s) :=
  ⟨1, zero_lt_one, eventually_within_small p zero_lt_one⟩

#print axioms eventually_within

end Kirchhoff.Gevrey.Drift
