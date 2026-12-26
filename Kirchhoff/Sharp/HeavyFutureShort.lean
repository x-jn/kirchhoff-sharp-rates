module

public import Kirchhoff.Sharp.HeavyFuture

@[expose] public section

/-!
# Direct transport on the two short ends of a light run

Where J² aˡ wⱼ ≤ 1, the raw energy bound suffices on an arbitrary
fragment of each generation. This covers intervals starting or ending
inside a half-stay, including a single outgoing arc.
-/

noncomputable section
namespace Kirchhoff.Gevrey.MeanTransfer.Future

open Real Finset Averaging Cascade Trial
open Gluing (Pair)
open Kirchhoff.Gevrey.MeanTransfer.Path (cut count beginAt lastIndex)

variable {a J P Q M : ℝ} {X : Shift} {N j A first stop : ℕ} {w : ℕ → ℕ}
  {μ β E L D b : ℝ} {S : ℕ} {Ω : Label → ℝ} {U : ℕ → Far.Arc (Mode N)}
  {i : Mode N} {y : ℕ → Pair}

private theorem light_rotation {W : ℝ} {l m : ℕ} (ha : 1 < a) (hW : 0 ≤ W)
    (hc : Path.H a J X m ≤ 2 * J^2 * a^m * X.w m) (hl : l ≤ j)
    (hh : J^2 * a^l * X.w j ≤ 1) (hjm : j ≤ m) :
    FarSum.freq a W l m * (Path.factor a * Path.H a J X m) ≤ W * Path.factor a * 2 := by
  have ha₀ := zero_lt_one.trans ha
  have hf := zero_lt_one.trans_le (Path.factor_ge_one ha)
  have h := (mul_le_mul_of_nonneg_left (X.decreasing hjm)
      (by positivity : 0 ≤ J^2 * a^l)).trans hh
  calc
    _ ≤ FarSum.freq a W l m * (Path.factor a * (2 * J^2 * a^m * X.w m)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hf.le)
        (FarSum.freq_nonneg ha₀ hW _ _)
    _ = W * Path.factor a * 2 * (J^2 * ((a⁻¹)^(m-l) * a^m) * X.w m) := by
      unfold FarSum.freq
      ring
    _ = W * Path.factor a * 2 * (J^2 * a^l * X.w m) := by
      rw [FarSum.shift_power ha₀ (hl.trans hjm)]
    _ ≤ _ := mul_le_of_le_one_right (by positivity) h

theorem short_light (ha : 1 < a) (hP : 0 < P)
    (hμ : 0 < μ) (hm : Far.Arc.control μ β E L ≤ M) (hd : D ≤ M)
    (hw : ∀ m < N, (count w m : ℝ) ≤ Path.factor a * Path.H a J X m)
    (hc : ∀ m, Path.H a J X m ≤ 2 * J^2 * a^m * X.w m)
    (had : Frequencies.Admissible S Ω) (hs : Far.Scaled S Ω a w U)
    (hl : P * a^i.val.1 ≤ Ω i.val) (hu : Ω i.val ≤ Q * a^i.val.1)
    (hv : ∀ k < cut w N, Far.Arc.Valid μ β E L D b (U k))
    (hy : ∀ k < cut w N, y (k+1) = (U k).action b i (y k))
    (hle : first ≤ stop) (hstop : stop ≤ cut w N)
    (hj : i.val.1 ≤ j) (hlight : J^2 * a^i.val.1 * X.w j ≤ 1)
    (hfirst : cut w j ≤ first) (hshort : stop ≤ cut w (j+A)) :
    Distortion (A * (2 * M^2 * Frequencies.scaleBound P Q * Path.factor a * 2))
      (pairSq (y first)) (pairSq (y stop)) := by
  have hW := Frequencies.scaleBound_pos hP Q
  have hf := zero_lt_one.trans_le (Path.factor_ge_one ha)
  let C := 2 * M^2 * Frequencies.scaleBound P Q * Path.factor a * 2
  have hC : 0 ≤ C := by unfold C; positivity
  rcases hle.eq_or_lt with heq | hne
  · subst stop
    exact (Distortion.refl _).mono (sizeSq_nonneg _ _) (sizeSq_nonneg _ _)
      (mul_nonneg (Nat.cast_nonneg _) hC)
  obtain ⟨j₀, n, hrun⟩ := Path.split_run hne hstop
  have hj₀ := Nat.le_of_lt_succ ((Path.cut_strictMono w).lt_iff_lt.mp
    (lt_of_le_of_lt hfirst hrun.start_lt))
  have hn := (Path.cut_strictMono w).lt_iff_lt.mp (hrun.finish.trans_le hshort)
  have hlen : n+1 ≤ A := by omega
  let t := beginAt w first j₀
  let q := lastIndex w first stop j₀
  let Z := fun k => pairSq (y k)
  have hblock : ∀ r ≤ n, Distortion C (Z (t r)) (Z (t r + q r + 1)) := by
    intro r hr
    have hp : Path.Piece N w (j₀+r) (t r) (q r) := hrun.piece hr
    have hrj := hj₀.trans (Nat.le_add_right j₀ r)
    let B := along U b i y (t r)
    have hchain : Chain M B (q r) := along_chain hμ hm hd
      (fun _ hk => hv _ (hp.valid hk)) (fun _ hk => hy _ (hp.valid hk))
    have hrate : ∀ k ≤ q r, (B k).ρ ≤ FarSum.freq a (Frequencies.scaleBound P Q)
        i.val.1 (j₀+r) :=
      fun _ hk => hp.freq_le (zero_lt_one.trans ha) had hs i hl hu (hj.trans hrj) hk
    have hcount := le_trans (Nat.cast_le.mpr hp.count_le) (hw _ hp.generation)
    have hbound : crudeCost M B (q r) ≤ C := by
      apply (hchain.crudeCost_le hrate hcount).trans
      apply le_trans (mul_le_mul_of_nonneg_left
        (light_rotation ha hW.le (hc _) hj hlight hrj) (by positivity : 0 ≤ 2 * M^2))
      exact le_of_eq (by unfold C; ring)
    have hres := hchain.raw.mono (sizeSq_nonneg _ _) (sizeSq_nonneg _ _) hbound
    unfold B at hres
    rw [along_start, along_finish (hy _ (hp.valid le_rfl))] at hres
    exact hres
  have hjoin : ∀ r < n, Distortion 0 (Z (t r + q r + 1)) (Z (t (r+1))) := by
    intro r hr
    unfold t q
    rw [hrun.link hr]
    exact Distortion.refl _
  have hres := Distortion.chain (u := fun _ => C) (w := fun _ => 0) hblock hjoin
  unfold t q at hres
  rw [sum_const_zero, add_zero, sum_const, card_range, nsmul_eq_mul,
    hrun.block_eq le_rfl, hrun.start_eq, hrun.finish_eq] at hres
  exact hres.mono (sizeSq_nonneg _ _) (sizeSq_nonneg _ _)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlen) hC)

end Kirchhoff.Gevrey.MeanTransfer.Future

#print axioms Kirchhoff.Gevrey.MeanTransfer.Future.short_light
