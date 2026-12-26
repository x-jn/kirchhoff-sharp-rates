module

public import Kirchhoff.Sharp.FarFuture
public import Kirchhoff.Gevrey.MeanTransferFixed

@[expose] public section

/-!
# Bidirectional far transfer for measured periodic families

Use the fast past unchanged. The slow future also uses observed averages
between successive periods. This file adapts the fixed-energy assembly
of Jianuo Xu in Gevrey/MeanTransferFixed.lean (CC BY 4.0).
-/

noncomputable section
namespace Kirchhoff.Gevrey.MeanTransfer.Fixed

open Real Filter Averaging Cascade Trial
open Gluing (Pair)

variable {B : Box} {K J R N p : ℕ} {w : ℕ → ℕ} {q : Pattern B K}
  {x : Table N w Pair} {time : Table N w Pair → Node N w → ℝ}
  {V Z C H : ℝ} {h : Frequencies.Admissible R q.freq}

/-- The maximum first-order errors inside generations and between periods
may both depend on the chosen family. -/
structure SquareUniform (B : Box) (H Z V C : ℝ) (p K J : ℕ) : Prop where
  past : Past.Budget (major B H) Z B.a B.shift B.L B.U B.ξ J K (Causal.budget K)
  future : Future.SquareBudget (major B H) V (B.d/2) C B.a B.shift B.L B.U B.ξ J
    (Causal.budget K) p K
  absorb : ∀ l, 2 * Real.exp (B.ξ * B.H J l / 2) ≤ Real.exp (B.ξ * B.H J l)

theorem eventual_square_uniform (B : Box) (H : ℝ) :
    ∀ᶠ K : ℕ in atTop, ∀ p : ℕ, 0 < p → ∀ Z ≥ (0:ℝ), ∀ V ≥ (0:ℝ), ∀ C ≥ (0:ℝ),
      ∀ᶠ J : ℕ in atTop, SquareUniform B H Z V C p K J := by
  have hm : 0 < major B H := B.hD.trans_le (le_max_left ..)
  filter_upwards [Past.eventual_budget B.ha B.hshift hm B.hL B.U B.hξ,
    Future.eventual_square B.ha B.hshift (major B H) (half_pos B.hd)
      B.hL B.U B.hξ] with K h₀ h₁
  intro p hp Z hZ V hV C hC
  filter_upwards [h₀ (Causal.budget K) Z hZ,
    h₁ p hp (Causal.budget K) (Nat.cast_nonneg _) V hV C hC, eventual_absorb B] with J h₂ h₃ h₄
  exact ⟨h₂,h₃,h₄⟩

namespace SquareUniform

variable {s t : ℕ} {y : ℕ → Pair}

theorem distortion (hu : SquareUniform B H Z V C p K J) (hw : Causal.Window K (B.base J) w)
    (ha : Observed H Z V h time x)
    (hrec : Future.Measured p w (arcs h time x) B.β B.a B.shift C) (i : Mode N)
    (hy : ∀ k < Path.cut w N, y (k+1) = matrix h time x k i (y k))
    (hs : s ≤ Path.cut w N) (ht : t ≤ Path.cut w N)
    (hf : Outside w K N i.val.1 s t) :
    Distortion (B.ξ * B.H J i.val.1) (pairSq (y s)) (pairSq (y t)) := by
  have hμ := half_pos B.hβ.1
  have hm : Far.Arc.control (B.β/2) B.β (ShortArcs.ceiling B.β B.E) H ≤ major B H :=
    le_max_right ..
  have hd : B.D ≤ major B H := le_max_left ..
  have hc := arcs_scaled h time x
  have hl := (q.bounds i.val).1
  have hr := (q.bounds i.val).2
  have hw' : ∀ m ≤ 4*N, w m ≤ Path.wait B.a J B.shift (m/4) + Causal.budget K :=
    fun m _ => Scale.window_nat_upper hw m
  have hy' (k : ℕ) (hk : k < Path.cut w N) :
      y (k+1) = (arcs h time x k).action B.β i (y k) := by
    rw [hy k hk, arcs_action h time x k hk i]
  have htime (k : ℕ) (hk : k < Path.cut w N) : B.d/2 ≤ (arcs h time x k).T := by
    obtain ⟨u,v,st,rfl⟩ := Trial.step_at (N := N) (w := w) hk
    rw [arcs_step _ _ _ st]
    exact (ha.duration u v st).1
  have aux {u v : ℕ} (huv : u ≤ v) (hv : v ≤ Path.cut w N)
      (hff : Outside w K N i.val.1 u v) :
      Distortion (B.ξ * B.H J i.val.1) (pairSq (y u)) (pairSq (y v)) := by
    rw [Outside,max_eq_right huv,min_eq_left huv] at hff
    rcases hff with hb | hb
    · exact hu.past.transfer hμ hm hd hw' h hc hl hr ha.valid ha.jumps hy' huv hb
    · exact hu.future hμ hm hd (fun m _ => Scale.window_cast hw m)
        h hc hl hr ha.valid htime ha.means hrec hy' hb huv hv
  rcases le_total s t with hst | hst
  · exact aux hst ht hf
  · exact (aux hst hs hf.symm).symm

theorem move_le (hu : SquareUniform B H Z V C p K J) (hw : Causal.Window K (B.base J) w)
    (ha : Observed H Z V h time x)
    (hrec : Future.Measured p w (arcs h time x) B.β B.a B.shift C) (i : Mode N)
    (hs : s ≤ Path.cut w N) (ht : t ≤ Path.cut w N)
    (hf : Outside w K N i.val.1 s t) (z : Pair) :
    ‖move (fun k => matrix h time x k i) s t z‖ ≤
      Real.exp (B.ξ * B.H J i.val.1) * ‖z‖ := by
  let A := fun k => matrix h time x k i
  have hh := pair_estimate (hu.distortion hw ha hrec i (y := fun k => move A s k z)
    (fun _ _ => move_succ A _ _ z) hs ht hf)
  rw [move_self] at hh
  exact hh.1.trans (mul_le_mul_of_nonneg_right (hu.absorb _) (norm_nonneg _))

end SquareUniform
end Kirchhoff.Gevrey.MeanTransfer.Fixed

#print axioms Kirchhoff.Gevrey.MeanTransfer.Fixed.eventual_square_uniform
#print axioms Kirchhoff.Gevrey.MeanTransfer.Fixed.SquareUniform.move_le
