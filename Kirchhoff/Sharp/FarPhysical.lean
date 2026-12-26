module

public import Kirchhoff.Sharp.FarSummation
public import Kirchhoff.Gevrey.MeanTransferRaw

@[expose] public section

/-!
# Complete light periods on the actual integer frequencies

The coefficient on each arc comes from the measured trial. Only the
separately propagated pair has to match at every chronological step.
-/

noncomputable section
namespace Kirchhoff.Gevrey.MeanTransfer.Future

open Real Filter Averaging Cascade Trial FarBlock
open Gluing (Pair)
open Kirchhoff.Gevrey.MeanTransfer.Path (cut cut_strictMono)

variable {a J W P Q M C d ε : ℝ} {X : Shift} {N p j n : ℕ} {w : ℕ → ℕ}
  {μ β E L D b : ℝ} {S : ℕ} {Ω : Label → ℝ} {U : ℕ → Far.Arc (Mode N)}
  {i : Mode N} {y : ℕ → Pair}

def wave (U : ℕ → Far.Arc (Mode N)) (b : ℝ) (i : Mode N) (y : ℕ → Pair) (k : ℕ) :=
  scalar (U k) b i (y k)

def tested (S : ℕ) (Ω : Label → ℝ) (i : Mode N) : ℝ :=
  (Frequencies.ω S Ω i.val : ℝ) / S

theorem wave_connected (hμ : 0 < μ) (hm : Far.Arc.control μ β E L ≤ M) (hd : D ≤ M)
    (hv : ∀ k < cut w N, Far.Arc.Valid μ β E L D b (U k))
    (hy : ∀ k < cut w N, y (k+1) = (U k).action b i (y k)) :
    FarBlock.Connected M N w (wave U b i y) :=
  ⟨fun _ hk => scalar_valid (hv _ hk) hμ hm hd _ _,
    fun k hk => Far.along_join (first := k) (n := 0) (hy k (Nat.lt_of_succ_lt hk))⟩

theorem wave_units (hs : Far.Scaled S Ω a w U) (b : ℝ) (i : Mode N) (y : ℕ → Pair) :
    InUnits a (tested S Ω i) N w (wave U b i y) := by
  intro e he r hr
  let s : Node N w := node he hr.le
  let t : Node N w := node he hr
  have hst : Step s t := ⟨rfl,rfl⟩
  change (U (stamp s)).ρ i = _
  rw [hs hst i, rate, tested, div_div, Frequencies.ρ]
  rfl

theorem wave_clock (ha : 1 < a) (hg : 1 < a * X.d) (hJ : 1 ≤ J)
    (hW : 0 ≤ W) (hP : 0 < P) (had : Frequencies.Admissible S Ω)
    (hl : P * a^i.val.1 ≤ Ω i.val) (hu : Ω i.val ≤ Q * a^i.val.1)
    (hw : ∀ m ≤ 4*N, |(w m : ℝ) - J^2 * a^(m/4) * X.w (m/4)| ≤ W) :
    FarBlock.Clock a J W (Frequencies.scaleBound P Q) (tested S Ω i) X N i.val.1 w := by
  have ha₀ := zero_lt_one.trans ha
  refine ⟨ha, hg, hJ, hW, (Frequencies.scaleBound_pos hP Q).le,
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_, hw⟩
  have hf := had.future_bound ha₀ hl hu le_rfl
  rw [Nat.sub_self, pow_zero, mul_one] at hf
  apply (div_le_iff₀ (by positivity : 0 < a^i.val.1)).mp
  rw [tested, div_div]
  exact hf

theorem wave_readings (h : FarBlock.Connected M N w (wave U b i y))
    (hM : 1 ≤ M) (hd : 0 < d) (hw : ∀ m ≤ 4*N, 0 < w m)
    (ht : ∀ k < cut w N, d ≤ (U k).T) :
    Readings N w (elapsed (wave U b i y)) (integral (wave U b i y)) M d := by
  refine ⟨hM, hd, hw, fun k hk => ⟨ht k hk, (h.valid k hk).stop⟩, ?_⟩
  intro k hk
  have hv := h.valid k hk
  unfold elapsed integral
  rw [mul_comm _ (wave U b i y k).mean]
  exact ⟨mul_le_mul_of_nonneg_right hv.mean_bounds.1 hv.time,
    mul_le_mul_of_nonneg_right hv.mean_bounds.2 hv.time⟩

/-- The comparison concerns the actual durations and stiffness integrals.
The variables on the right do not include the propagated vector. -/
def Measured (p : ℕ) (w : ℕ → ℕ) (U : ℕ → Far.Arc (Mode N)) (b a : ℝ)
    (X : Shift) (C : ℝ) :=
  Recurrent p N w (fun k => (U k).T) (fun k => (U k).T * Raw.mean U b k) (amplitude a X) C

theorem wave_finish {t : ℕ} (ht : 0 < t) (ht' : t ≤ cut w N)
    (hy : ∀ k < cut w N, y (k+1) = (U k).action b i (y k)) :
    (wave U b i y (t-1)).S (wave U b i y (t-1)).T = pairSq (y t) := by
  have h := hy (t-1) (by omega)
  rw [Nat.sub_add_cancel ht] at h
  rw [h]
  exact scalar_stop ..

/-- The estimate includes zero periods, for use when a short path is cut
into two end pieces. -/
theorem whole_light (hc : FarBlock.Clock a J W (Frequencies.scaleBound P Q)
    (tested S Ω i) X N i.val.1 w)
    (hs : Far.Scaled S Ω a w U) (h : FarBlock.Connected M N w (wave U b i y))
    (hr : Readings N w (elapsed (wave U b i y)) (integral (wave U b i y)) M d)
    (ht : Measured p w U b a X C) (hC : 0 ≤ C)
    (hy : ∀ k < cut w N, y (k+1) = (U k).action b i (y k))
    (hp : 0 < p) (hj₀ : 0 < j) (hl : i.val.1 ≤ j) (hj : beginAt j p n ≤ N)
    (hlight : J^2 * a^i.val.1 * X.w j ≤ 1) (he : 0 ≤ ε) (hsmall : Small a J ε X) :
    Distortion (|FarBlock.fixedCost a W (Frequencies.scaleBound P Q) M d C X p| +
      phaseCost a W (Frequencies.scaleBound P Q) M p * (ε * (J^2 * a^i.val.1 * X.w i.val.1)))
      (pairSq (y (cut w j))) (pairSq (y (cut w (beginAt j p n)))) := by
  cases n with
  | zero =>
    rw [beginAt_zero]
    apply (Distortion.refl _).mono (sizeSq_nonneg ..) (sizeSq_nonneg ..)
    have hm := hr.positive
    have ha := hc.a_pos
    have hw := X.positive i.val.1
    unfold phaseCost
    positivity
  | succ n =>
    have hh := h.complete (wave_units hs b i y) hc hr ht hC hp hj₀ hl hj hlight hsmall
    have hstart : (wave U b i y (cut w j)).S 0 = pairSq (y (cut w j)) := scalar_zero ..
    have hpos : 0 < cut w (beginAt j p (n+1)) :=
      (Nat.zero_le (cut w 0)).trans_lt (cut_strictMono w (hj₀.trans_le (beginAt_ge ..)))
    rw [hstart, wave_finish hpos ((cut_strictMono w).monotone hj) hy] at hh
    exact hh.mono (sizeSq_nonneg ..) (sizeSq_nonneg ..) (add_le_add (le_abs_self _) le_rfl)

end Kirchhoff.Gevrey.MeanTransfer.Future

#print axioms Kirchhoff.Gevrey.MeanTransfer.Future.whole_light
