module

public import Kirchhoff.Sharp.Inverse

@[expose] public section

/-!
# Inversion at iterated logarithmic scales

A comparison for a slowly varying clock generally determines only a
comparison after taking the appropriate number of logarithms. The
frequency and moment estimates can be inserted on an arbitrary filter.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Filter Set
open scoped Topology

variable {α : Type*} {l : Filter α} {X h z : α → ℝ} {p q : ℝ}

theorem iterated_log_tendsto (hX : Tendsto X l atTop) (k : ℕ) :
    Tendsto (fun t => log^[k] (X t)) l atTop := by
  induction k with
  | zero => exact hX
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact Real.tendsto_log_atTop.comp ih

theorem log_moment_ratio (hX : Tendsto X l atTop)
    (hz : Comparable l z (fun t => X t ^ p)) :
    Tendsto (fun t => log (z t) / log (X t)) l (𝓝 p) := by
  have hc : Comparable l z (fun t => X t ^ (p+1-1) * log (X t) ^ (0:ℝ)) := by
    simpa only [Real.rpow_zero, mul_one, add_sub_cancel_right] using hz
  have ht := (clock_log_ratio (γ := p+1) (b := 0) hX hc).neg
  simpa only [one_div, Real.log_inv, neg_div, neg_neg, neg_sub, add_sub_cancel_right] using ht

theorem Comparable.log_of_pow (hz : Comparable l z (fun t => X t ^ p))
    (hX : Tendsto X l atTop) (hp : 0 < p) :
    Comparable l (fun t => log (z t)) (fun t => log (X t)) :=
  Comparable.of_tendsto_div hp ((hX.eventually (eventually_gt_atTop 1)).mono
    fun _ ht => log_pos ht) (log_moment_ratio hX hz)

theorem Comparable.take_log (hz : Comparable l z X) (hX : Tendsto X l atTop) :
    Comparable l (fun t => log (z t)) (fun t => log (X t)) :=
  Comparable.log_of_pow (by simpa only [Real.rpow_one] using hz) hX one_pos

theorem Comparable.iterated_log (hz : Comparable l z (fun t => X t ^ p))
    (hX : Tendsto X l atTop) (hp : 0 < p) (k : ℕ) :
    Comparable l (fun t => log^[k+1] (z t)) (fun t => log^[k+1] (X t)) := by
  induction k with
  | zero => exact hz.log_of_pow hX hp
  | succ k ih =>
    have hh := ih.take_log (iterated_log_tendsto hX (k+1))
    simpa only [Function.iterate_succ_apply'] using hh

theorem negative_power_clock (hq : 1 < q) (hX : Tendsto X l atTop)
    (hc : Comparable l h (fun t => X t ^ (1-q))) :
    Comparable l X (fun t => h t ^ (-1 / (q-1))) := by
  have h₀ := hX.eventually (eventually_gt_atTop 0)
  have hd := sub_pos.mpr hq
  have hpow := hc.rpow (h₀.mono fun _ ht => Real.rpow_pos_of_pos ht _) (-1/(q-1))
  refine hpow.symm.congr ?_ EventuallyEq.rfl
  filter_upwards [h₀] with t ht
  rw [← Real.rpow_mul ht.le, show (1-q) * (-1 / (q-1)) = 1 by field_simp; ring,
    Real.rpow_one]

/-- Any finite positive number of logarithms can be used. No comparison
of the original unlogged moments is asserted by this inversion. -/
theorem iterated_clock_moment (k : ℕ) (hq : 1 < q) (hX : Tendsto X l atTop) (hp : 0 < p)
    (hc : Comparable l h (fun t => (log^[k+1] (X t)) ^ (1-q)))
    (hz : Comparable l z (fun t => X t ^ p)) :
    Comparable l (fun t => log^[k+1] (z t)) (fun t => h t ^ (-1 / (q-1))) :=
  (hz.iterated_log hX hp k).trans (negative_power_clock hq (iterated_log_tendsto hX _) hc)

theorem double_clock_moment (hq : 1 < q) (hX : Tendsto X l atTop) (hp : 0 < p)
    (hc : Comparable l h (fun t => log (log (X t)) ^ (1-q)))
    (hz : Comparable l z (fun t => X t ^ p)) :
    Comparable l (fun t => log (log (z t))) (fun t => h t ^ (-1 / (q-1))) :=
  iterated_clock_moment 1 hq hX hp hc hz

#print axioms iterated_clock_moment
#print axioms double_clock_moment

end Kirchhoff.Sharp
