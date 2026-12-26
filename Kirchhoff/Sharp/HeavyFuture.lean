module

public import Kirchhoff.Sharp.HeavyFutureCost

@[expose] public section

/-!
# The early part of a far future

The heavy part of a run ends before the first generation whose estimated
phase is less than one. A run can start or end inside a generation.
The measured means are used on their actual arcs, including the partial
generations at the boundaries.

Adapted from Jianuo Xu, Gevrey/MeanTransferFuture,
ce2beb3e420baa4b9fc26f1520cacfe27ef0c743 (CC BY 4.0).
-/

noncomputable section

namespace Kirchhoff.Gevrey.MeanTransfer.Future

open Real Set Finset Filter Averaging Cascade Trial
open Gluing (Pair)
open Kirchhoff.Gevrey.MeanTransfer.Path (cut count beginAt lastIndex)
open scoped Topology

variable {M V a : ℝ} {X : Shift} {P Q δ J : ℝ} {K : ℕ}

/-- The conclusion is a two-sided bound for the squared Euclidean norm. -/
def HeavyBudget (M V a : ℝ) (X : Shift) (P Q δ J : ℝ) (K : ℕ) : Prop :=
  ∀ {N : ℕ} {w : ℕ → ℕ} {μ β E L D b : ℝ} {S : ℕ} {Ω : Label → ℝ}
    {U : ℕ → Far.Arc (Mode N)} {i : Mode N} {y : ℕ → Pair} {first stop : ℕ},
    0 < μ → Far.Arc.control μ β E L ≤ M → D ≤ M →
    (∀ j < N, (count w j : ℝ) ≤ Path.factor a * Path.H a J X j) →
    (∀ j, Path.H a J X j ≤ 2 * J^2 * a^j * X.w j) →
    Frequencies.Admissible S Ω → Far.Scaled S Ω a w U →
    P * a^i.val.1 ≤ Ω i.val → Ω i.val ≤ Q * a^i.val.1 →
    (∀ k < cut w N, Far.Arc.Valid μ β E L D b (U k)) →
    Raw.Cap N w (Raw.increment U b) V →
    (∀ k < cut w N, y (k+1) = (U k).action b i (y k)) →
    cut w (min N (i.val.1+K+1)) ≤ first → first ≤ stop → stop ≤ cut w N →
    (∀ j < N, cut w j < stop → first < stop → 1 ≤ J^2 * a^i.val.1 * X.w j) →
    Distortion (δ * Path.H a J X i.val.1) (pairSq (y first)) (pairSq (y stop))

theorem eventual_heavy (ha : 1 < a) (hx : X.Square a) (M : ℝ) (hP : 0 < P) (Q : ℝ)
    (hδ : 0 < δ) :
    ∀ᶠ K : ℕ in atTop, ∀ V ≥ (0:ℝ), ∀ᶠ J : ℕ in atTop,
      HeavyBudget M V a X P Q δ J K := by
  filter_upwards [eventual_heavy_cost ha hx M (Frequencies.scaleBound_pos hP Q).le hδ]
    with K hk
  intro V hV
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (hk V hV)] with J hJ
  intro N w μ β E L D b S Ω U i y first stop
    hμ hm hd hw hc had hs hl hu hv ht hy hf hle hstop hheavy
  rcases hle.eq_or_lt with heq | hne
  · subst stop
    exact (Distortion.refl _).mono (sizeSq_nonneg _ _) (sizeSq_nonneg _ _)
      (mul_nonneg hδ.le (Nat.cast_nonneg _))
  obtain ⟨j₀, n, hrun⟩ := Path.split_run hne hstop
  let t := beginAt w first j₀
  let q := lastIndex w first stop j₀
  let A := fun r => along U b i y (t r)
  let B := fun r k => (A r k).mean
  have hpiece : ∀ r ≤ n, Path.Piece N w (j₀+r) (t r) (q r) :=
    fun _ hr => hrun.piece hr
  have hfar := hrun.far hf
  have hrate : ∀ r ≤ n, ∀ k ≤ q r, (A r k).ρ ≤
      FarSum.freq a (Frequencies.scaleBound P Q) i.val.1 (j₀+r) :=
    fun r hr _ hk' => (hpiece r hr).freq_le (zero_lt_one.trans ha) had hs i hl hu
      (by omega) hk'
  have hcount : ∀ r ≤ n, ↑(q r + 1) ≤ Path.factor a * Path.H a J X (j₀+r) := by
    intro r hr
    have h := hpiece r hr
    exact le_trans (Nat.cast_le.mpr h.count_le) (hw _ h.generation)
  have hchain : ∀ r ≤ n, Chain M (A r) (q r) :=
    fun r hr => along_chain hμ hm hd (fun _ hk' => hv _ ((hpiece r hr).valid hk'))
      (fun _ hk' => hy _ ((hpiece r hr).valid hk'))
  have hjoin : ∀ r < n, (A r (q r)).S (A r (q r)).T = (A (r+1) 0).S 0 := by
    intro r hr
    unfold A
    rw [along_finish (hy _ ((hpiece r hr.le).valid le_rfl)), along_start]
    unfold t q
    rw [hrun.link hr]
  have hmean : ∀ r ≤ n, ∀ k ≤ q r, Admissible M (B r k) :=
    fun r hr k hk' => ((hchain r hr).valid k hk').mean_bounds
  have hvar : ∀ r ≤ n, variation (B r) (q r) ≤ V :=
    fun r hr => ht.means (hpiece r hr)
  have hmis : ∀ r ≤ n, mismatch (A r) (B r) (q r) ≤ 0 := by
    intro r _
    simp [mismatch,B]
  let G := (Finset.range (n+1)).image (fun r => j₀+r)
  have hinj : Set.InjOn (fun r => j₀+r) (Finset.range (n+1) : Set ℕ) :=
    fun _ _ _ _ heq => Nat.add_left_cancel heq
  have hj : ∀ j ∈ G, i.val.1 + K ≤ j := by
    intro j hg
    obtain ⟨r, _, rfl⟩ := mem_image.mp hg
    exact hfar.le.trans (Nat.le_add_right _ _)
  have hh : ∀ j ∈ G, 1 ≤ (J:ℝ)^2 * a^i.val.1 * X.w j := by
    intro j hg
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hg
    have hr' := Nat.le_of_lt_succ (mem_range.mp hr)
    exact hheavy _ (hpiece r hr').generation (lt_of_le_of_lt
      ((Path.cut_strictMono w).monotone (Nat.add_le_add_left hr' j₀)) hrun.finish) hne
  have hcost := hJ hc (hchain 0 (Nat.zero_le _)).one i.val.1 G hj hh
  unfold G at hcost
  rw [sum_image hinj] at hcost
  have hprod := Averaging.product (r := fun r => FarSum.freq a (Frequencies.scaleBound P Q)
      i.val.1 (j₀+r)) (H := fun r => Path.factor a * Path.H a J X (j₀+r))
    (B := B) (V := fun _ => V) (D := fun _ => 0) hchain hjoin hmean hrate hcount hmis hvar
  have result := hprod.mono (sizeSq_nonneg _ _) (sizeSq_nonneg _ _) hcost
  unfold A at result
  rw [along_start, along_finish (hy _ ((hpiece n le_rfl).valid le_rfl))] at result
  unfold t q at result
  rw [hrun.block_eq le_rfl, hrun.start_eq, hrun.finish_eq] at result
  exact result

end Kirchhoff.Gevrey.MeanTransfer.Future

#print axioms Kirchhoff.Gevrey.MeanTransfer.Future.eventual_heavy
