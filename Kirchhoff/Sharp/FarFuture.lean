module

public import Kirchhoff.Sharp.FarLight
public import Kirchhoff.Sharp.HeavyFutureSplit

@[expose] public section

/-!
# The full far-future estimate under the squared test

Choose the width before the period and the two variation bounds. For a
given path the phase threshold divides it into at most two intervals.
The early one uses the measured individual return means. The late one
uses the signed integral on full periods of generations.
-/

noncomputable section
namespace Kirchhoff.Gevrey.MeanTransfer.Future

open Real Filter Averaging Cascade Trial
open Gluing (Pair)
open Kirchhoff.Gevrey.MeanTransfer.Path (cut)

variable {a J W P Q M C V d δ : ℝ} {X : Shift} {N p K : ℕ} {w : ℕ → ℕ}

theorem window_bounds (ha : 1 < a) (hg : 1 < a * X.d) (hJ : 1 ≤ J) (hW : W ≤ J^2)
    (hw : ∀ m ≤ 4*N, Path.H a J X (m/4) ≤ (w m : ℝ) ∧
      (w m : ℝ) ≤ Path.H a J X (m/4) + W) :
    (∀ m ≤ 4*N, 0 < w m) ∧
    (∀ m ≤ 4*N, |(w m : ℝ) - J^2 * a^(m/4) * X.w (m/4)| ≤ W+1) ∧
    (∀ m ≤ 4*N, (w m : ℝ) ≤ 2 * Path.H a J X (m/4)) := by
  have h₀ (j : ℕ) : J^2 ≤ J^2 * a^j * X.w j := by
    rw [mul_assoc]
    exact le_mul_of_one_le_right (sq_nonneg _) ((one_le_pow₀ hg.le).trans
      (Shift.geometric_floor ha hg j))
  have h₁ (j : ℕ) : J^2 * a^j * X.w j ≤ Path.H a J X j := Nat.le_ceil _
  have h₂ (j : ℕ) : J^2 ≤ Path.H a J X j := (h₀ j).trans (h₁ j)
  refine ⟨?_, ?_, ?_⟩
  · intro m hm
    have hj : 0 < J^2 := zero_lt_one.trans_le (one_le_pow₀ hJ)
    have h := hj.trans_le ((h₂ _).trans (hw m hm).1)
    exact_mod_cast h
  · intro m hm
    have hlow := (h₁ _).trans (hw m hm).1
    have hup : Path.H a J X (m/4) < J^2 * a^(m/4) * X.w (m/4) + 1 :=
      Nat.ceil_lt_add_one ((sq_nonneg _).trans (h₀ _))
    rw [abs_of_nonneg (sub_nonneg.mpr hlow)]
    linarith only [(hw m hm).2, hup]
  · intro m hm
    linarith only [(hw m hm).2, hW, h₂ (m/4)]

def SquareBudget (M V d C a : ℝ) (X : Shift) (P Q δ J W : ℝ) (p K : ℕ) : Prop :=
  ∀ {N : ℕ} {w : ℕ → ℕ} {μ β E L D b : ℝ} {S : ℕ} {Ω : Label → ℝ}
    {U : ℕ → Far.Arc (Mode N)} {i : Mode N} {y : ℕ → Pair} {first stop : ℕ},
    0 < μ → Far.Arc.control μ β E L ≤ M → D ≤ M →
    (∀ m ≤ 4*N, Path.H a J X (m/4) ≤ (w m : ℝ) ∧ (w m : ℝ) ≤ Path.H a J X (m/4) + W) →
    Frequencies.Admissible S Ω → Far.Scaled S Ω a w U →
    P * a^i.val.1 ≤ Ω i.val → Ω i.val ≤ Q * a^i.val.1 →
    (∀ k < cut w N, Far.Arc.Valid μ β E L D b (U k)) →
    (∀ k < cut w N, d ≤ (U k).T) →
    Raw.Cap N w (Raw.increment U b) V → Measured p w U b a X C →
    (∀ k < cut w N, y (k+1) = (U k).action b i (y k)) →
    cut w (min N (i.val.1+K+1)) ≤ first → first ≤ stop → stop ≤ cut w N →
    Distortion (δ * Path.H a J X i.val.1) (pairSq (y first)) (pairSq (y stop))

theorem SquareBudget.of_parts (ha : 1 < a) (hg : 1 < a * X.d) (hJ : 1 ≤ J) (hW : W ≤ J^2)
    (hh : HeavyBudget M V a X P Q (δ/2) J K)
    (hl : LightBudget M d C a X P Q (δ/2) J (W+1) p K) :
    SquareBudget M V d C a X P Q δ J W p K := by
  intro N w μ β E L D b S Ω U i y first stop
    hμ hm hD hw had hs hlo hup hv htime hmean ht hy hf hle hstop
  obtain ⟨hpos,hround,hsize⟩ := window_bounds ha hg hJ hW hw
  obtain ⟨hc,hH⟩ := count_H ha hg hJ hsize
  obtain ⟨mid,hf',hs',hheavy,hlight⟩ :=
    split_heavy_light (X := X) (J := J) (w := w) (N := N) (l := i.val.1) ha hle
  have h₁ := hh hμ hm hD hc hH had hs hlo hup hv hmean hy hf hf' (hs'.trans hstop) hheavy
  have h₂ := hl hμ hm hD hpos hround hc hH had hs hlo hup hv htime ht hy
    (hf.trans hf') hs' hstop hlight
  rw [show δ * Path.H a J X i.val.1 = δ/2 * Path.H a J X i.val.1 +
    δ/2 * Path.H a J X i.val.1 by ring]
  exact h₁.trans h₂

theorem eventual_square (ha : 1 < a) (hx : X.Square a) (M : ℝ) (hd : 0 < d)
    (hP : 0 < P) (Q : ℝ) (hδ : 0 < δ) :
    ∀ᶠ K : ℕ in atTop, ∀ p : ℕ, 0 < p → ∀ W ≥ (0:ℝ), ∀ V ≥ (0:ℝ), ∀ C ≥ (0:ℝ),
      ∀ᶠ J : ℕ in atTop, SquareBudget M V d C a X P Q δ J W p K := by
  filter_upwards [eventual_heavy ha hx M hP Q (half_pos hδ)] with K hh
  intro p hp W hW V hV C hC
  have ht : Tendsto (fun J : ℕ => (J:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hh V hV,
    eventual_light ha hx M hd hP Q (half_pos hδ) hp K (add_nonneg hW zero_le_one) hC,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    ht.eventually (eventually_ge_atTop W)] with J h₁ h₂ hJ hj
  exact SquareBudget.of_parts ha hx.growth hJ hj h₁ h₂

end Kirchhoff.Gevrey.MeanTransfer.Future

#print axioms Kirchhoff.Gevrey.MeanTransfer.Future.eventual_square
