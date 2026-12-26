module

public import Kirchhoff.Sharp.FarPhysical
public import Kirchhoff.Sharp.HeavyFutureShort

@[expose] public section

/-!
# The low-phase part of an arbitrary far-future path

A chronological run may start and end inside a generation. Compare its
first endpoint backwards to the start of its generation, use whole periods
from there and pay for the last incomplete period by direct integration.
-/

noncomputable section
namespace Kirchhoff.Gevrey.MeanTransfer.Future

open Real Filter Averaging Cascade Trial FarBlock
open Gluing (Pair)
open Kirchhoff.Gevrey.MeanTransfer.Path (cut cut_strictMono)

variable {a J W P Q M C d ε δ : ℝ} {X : Shift} {N p j n K first stop : ℕ} {w : ℕ → ℕ}

theorem join_light {Y : ℕ → ℝ} {R B : ℝ}
    (hp : 0 < p) (hr : Path.Run N w first stop j n)
    (hs : ∀ k ≥ j, ∀ s t : ℕ, s ≤ t → t ≤ cut w N → cut w k ≤ s → t ≤ cut w (k+p) →
      Distortion R (Y s) (Y t))
    (hf : ∀ m, beginAt j p m ≤ N →
      Distortion B (Y (cut w j)) (Y (cut w (beginAt j p m)))) :
    Distortion (2*R+B) (Y first) (Y stop) := by
  let k := beginAt j p (n/p)
  have hm := Nat.mod_add_div n p
  rw [Nat.mul_comm p] at hm
  have hle : k ≤ j+n := by unfold k beginAt; omega
  have hgt : j+n+1 ≤ k+p := by
    have := Nat.mod_lt n hp
    unfold k beginAt
    omega
  have he := hr.finish_le.trans ((cut_strictMono w).monotone hr.retained)
  have h₀ := hs j le_rfl (cut w j) first hr.start (hr.nonempty.le.trans he) le_rfl
    (hr.start_lt.le.trans ((cut_strictMono w).monotone (Nat.add_le_add_left hp j)))
  have h₁ := hf (n/p) (hle.trans hr.retained.le)
  have h₂ := hs k (beginAt_ge ..) (cut w k) stop
    (((cut_strictMono w).monotone hle).trans hr.finish.le) he le_rfl
    (hr.finish_le.trans ((cut_strictMono w).monotone hgt))
  rw [show 2*R+B = R+B+R by ring]
  exact (h₀.symm.trans h₁).trans h₂

def shortCost (a P Q M : ℝ) (p : ℕ) :=
  (p : ℝ) * (2 * M^2 * Frequencies.scaleBound P Q * Path.factor a * 2)

def lightFixed (a W P Q M d C : ℝ) (X : Shift) (p : ℕ) :=
  2 * shortCost a P Q M p + |FarBlock.fixedCost a W (Frequencies.scaleBound P Q) M d C X p|

def lightPhase (a W P Q M : ℝ) (p : ℕ) :=
  phaseCost a W (Frequencies.scaleBound P Q) M p

/-- Absorb both the fixed endpoint cost and the sum of squared durations.
The constants may depend on the pattern chosen after the width. -/
theorem eventual_light_cost (ha : 1 < a) (hx : X.Square a) (hδ : 0 < δ) (R B : ℝ) :
    ∀ᶠ J : ℕ in atTop, ∃ ε : ℝ, 0 < ε ∧ Small a J ε X ∧ ∀ l : ℕ,
      R + B * (ε * ((J:ℝ)^2 * a^l * X.w l)) ≤ δ * Path.H a J X l := by
  let ε := (δ/2) / (|B|+1)
  have he : 0 < ε := by unfold ε; positivity
  have hB : B * ε ≤ δ/2 := by
    apply (mul_le_mul_of_nonneg_right
      ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one)) he.le).trans
    unfold ε
    rw [mul_comm, div_mul_cancel₀ _ (by positivity : |B|+1 ≠ 0)]
  have ht : Tendsto (fun J : ℕ => δ/2 * (J:ℝ)^2) atTop atTop :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (half_pos hδ)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_small hx he),
    ht.eventually (eventually_ge_atTop R)] with J hs hJ
  refine ⟨ε, he, hs, ?_⟩
  intro l
  have h₀ : (J:ℝ)^2 ≤ (J:ℝ)^2 * a^l * X.w l := by
    rw [mul_assoc]
    exact le_mul_of_one_le_right (sq_nonneg _) ((one_le_pow₀ hx.growth.le).trans
      (Shift.geometric_floor ha hx.growth l))
  have h₁ : (J:ℝ)^2 * a^l * X.w l ≤ Path.H a J X l := Nat.le_ceil _
  have hd := (half_pos hδ).le
  rw [← mul_assoc B]
  apply (add_le_add (hJ.trans (mul_le_mul_of_nonneg_left h₀ hd))
    (mul_le_mul_of_nonneg_right hB ((sq_nonneg _).trans h₀))).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left h₁ hδ.le)
  exact le_of_eq (by ring)

/-- A uniformly small cost on every path all of whose generations are
light. The reference measurements use the supplied period p. -/
def LightBudget (M d C a : ℝ) (X : Shift) (P Q δ J W : ℝ) (p K : ℕ) : Prop :=
  ∀ {N : ℕ} {w : ℕ → ℕ} {μ β E L D b : ℝ} {S : ℕ} {Ω : Label → ℝ}
    {U : ℕ → Far.Arc (Mode N)} {i : Mode N} {y : ℕ → Pair} {first stop : ℕ},
    0 < μ → Far.Arc.control μ β E L ≤ M → D ≤ M →
    (∀ m ≤ 4*N, 0 < w m) →
    (∀ m ≤ 4*N, |(w m : ℝ) - J^2 * a^(m/4) * X.w (m/4)| ≤ W) →
    (∀ j < N, (Path.count w j : ℝ) ≤ Path.factor a * Path.H a J X j) →
    (∀ j, Path.H a J X j ≤ 2 * J^2 * a^j * X.w j) →
    Frequencies.Admissible S Ω → Far.Scaled S Ω a w U →
    P * a^i.val.1 ≤ Ω i.val → Ω i.val ≤ Q * a^i.val.1 →
    (∀ k < cut w N, Far.Arc.Valid μ β E L D b (U k)) →
    (∀ k < cut w N, d ≤ (U k).T) → Measured p w U b a X C →
    (∀ k < cut w N, y (k+1) = (U k).action b i (y k)) →
    cut w (min N (i.val.1+K+1)) ≤ first → first ≤ stop → stop ≤ cut w N →
    (∀ j < N, first < cut w (j+1) → first < stop → J^2 * a^i.val.1 * X.w j ≤ 1) →
    Distortion (δ * Path.H a J X i.val.1) (pairSq (y first)) (pairSq (y stop))

theorem eventual_light (ha : 1 < a) (hx : X.Square a) (M : ℝ) (hd : 0 < d)
    (hP : 0 < P) (Q : ℝ) (hδ : 0 < δ) (hp : 0 < p) (K : ℕ)
    (hW : 0 ≤ W) (hC : 0 ≤ C) :
    ∀ᶠ J : ℕ in atTop, LightBudget M d C a X P Q δ J W p K := by
  have ha₀ := zero_lt_one.trans ha
  filter_upwards [eventual_light_cost ha hx hδ (lightFixed a W P Q M d C X p)
    (lightPhase a W P Q M p), tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (1:ℝ))] with J hcost hJ
  intro N w μ β E L D b S Ω U i y first stop
    hμ hm hD hpos hround hw hc had hs hl hu hv htime ht hy hf hle hstop hlight
  rcases hle.eq_or_lt with heq | hne
  · subst stop
    exact (Distortion.refl _).mono (sizeSq_nonneg ..) (sizeSq_nonneg ..)
      (mul_nonneg hδ.le (Nat.cast_nonneg _))
  obtain ⟨ε, he, hsmall, hbound⟩ := hcost
  obtain ⟨j, n, hr⟩ := Path.split_run hne hstop
  have hfar := hr.far hf
  have hj : i.val.1 ≤ j := by omega
  have hj₀ : 0 < j := by omega
  have hjN : j < N := lt_of_le_of_lt (Nat.le_add_right ..) hr.retained
  have h₀ := hlight j hjN hr.start_lt hne
  have hclock := wave_clock ha hx.growth hJ hW hP had hl hu hround
  have hconn := wave_connected hμ hm hD hv hy
  have hM : 1 ≤ M := (show 1 ≤ Far.Arc.control μ β E L from le_max_left ..).trans hm
  have hread := wave_readings hconn hM hd hpos htime
  let r := shortCost a P Q M p
  let r' := |FarBlock.fixedCost a W (Frequencies.scaleBound P Q) M d C X p| +
    phaseCost a W (Frequencies.scaleBound P Q) M p * (ε * ((J:ℝ)^2 * a^i.val.1 * X.w i.val.1))
  have hshort : ∀ k ≥ j, ∀ s t : ℕ, s ≤ t → t ≤ cut w N → cut w k ≤ s → t ≤ cut w (k+p) →
      Distortion r (pairSq (y s)) (pairSq (y t)) := by
    intro k hk s t hst ht' hs' he'
    have hh := (mul_le_mul_of_nonneg_left (X.decreasing hk)
      (by positivity : 0 ≤ (J:ℝ)^2 * a^i.val.1)).trans h₀
    exact short_light ha hP hμ hm hD hw hc had hs hl hu hv hy hst ht'
      (hj.trans hk) hh hs' he'
  have hfull : ∀ m, beginAt j p m ≤ N →
      Distortion r' (pairSq (y (cut w j))) (pairSq (y (cut w (beginAt j p m)))) :=
    fun _ hN => whole_light hclock hs hconn hread ht hC hy hp hj₀ hj hN h₀ he.le hsmall
  apply (join_light (Y := fun k => pairSq (y k)) hp hr hshort hfull).mono
    (sizeSq_nonneg ..) (sizeSq_nonneg ..)
  unfold r r'
  rw [← add_assoc]
  exact hbound _

end Kirchhoff.Gevrey.MeanTransfer.Future

#print axioms Kirchhoff.Gevrey.MeanTransfer.Future.eventual_light
