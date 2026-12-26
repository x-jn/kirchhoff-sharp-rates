module

public import Kirchhoff.Sharp.NecessaryOscillationBase

@[expose] public section

/-!
# Integrated departure from a reference stiffness

The oscillator energy measured at a fixed stiffness L has logarithmic
growth at most the frequency times |c-L|/√L. Integrating this estimate
retains the mean departure on the chosen time interval. The reference
stiffness can be chosen separately on each interval.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter MeasureTheory Necessary
open scoped Topology

variable {X : Flow} {T t s L ω : ℝ}

def centerDeparture (X : Flow) (L t s : ℝ) : ℝ :=
  ∫ v in t..s, |X.c v - L| / √L

private theorem departure_cont (h : X.Valid T) (ht : t ∈ Ico 0 T) (hs : s ∈ Ico t T) :
    ContinuousOn (fun v => |X.c v-L| / √L) (Icc t s) := by
  have hc : ContinuousOn X.c (Icc t s) := by
    intro r hr
    exact ((h.dc r ⟨ht.1.trans hr.1,hr.2.trans_lt hs.2⟩).mono
      (show Icc t s ⊆ Ici 0 from fun _ hv => ht.1.trans hv.1)).continuousWithinAt
  exact (hc.sub continuousOn_const).abs.div_const _

theorem centerDeparture_nonneg (X : Flow) (L : ℝ) (ht : t ≤ s) :
    0 ≤ centerDeparture X L t s :=
  intervalIntegral.integral_nonneg ht (fun _ _ => by positivity)

theorem centerDeparture_le (h : X.Valid T) (ht : t ∈ Ico 0 T) (hs : s ∈ Ico t T)
    (hc : ∀ r ∈ Icc t s, |X.c r-L| / √L ≤ ω) :
    centerDeparture X L t s ≤ ω*(s-t) := by
  have hi : IntervalIntegrable (fun v => |X.c v-L| / √L) volume t s :=
    (departure_cont (L := L) h ht hs).intervalIntegrable_of_Icc hs.1
  exact (intervalIntegral.integral_mono_on hs.1 hi intervalIntegrable_const hc).trans_eq
    (by rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm])

private theorem departure_deriv (h : X.Valid T) (ht : t ∈ Ico 0 T)
    (hs : s ∈ Ico t T) {r : ℝ} (hr : r ∈ Icc t s) :
    HasDerivWithinAt (centerDeparture X L t) (|X.c r-L| / √L) (Icc t s) r := by
  have hc := departure_cont (L := L) h ht hs
  have hi : IntervalIntegrable (fun v => |X.c v-L| / √L) volume t r :=
    (hc.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1
  have := Fact.mk hr
  exact intervalIntegral.integral_hasDerivWithinAt_right hi
    (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r) (hc r hr)

private theorem weighted_growth {f g : ℝ → ℝ} {a : ℝ}
    (h : X.Valid T) (ht : t ∈ Ico 0 T) (hs : s ∈ Ico t T)
    (hd : ∀ r ∈ Icc t s, HasDerivWithinAt f (g r) (Icc t s) r)
    (hp : ∀ r ∈ Icc t s, g r ≤ a * (|X.c r-L| / √L) * f r) :
    f s ≤ exp (a * centerDeparture X L t s) * f t := by
  let W := fun r => exp (-(a*centerDeparture X L t r))
  let G := fun r => (g r - a * (|X.c r-L| / √L) * f r) * W r
  have hd' (r : ℝ) (hr : r ∈ Icc t s) :
      HasDerivWithinAt (fun v => f v * W v) (G r) (Icc t s) r := by
    have hw : HasDerivWithinAt W (-(a*(|X.c r-L| / √L)) * W r) (Icc t s) r := by
      rw [mul_comm]
      exact ((departure_deriv h ht hs hr).const_mul a).neg.exp
    apply ((hd _ hr).fun_mul hw).congr_deriv
    unfold G
    ring
  have hm : AntitoneOn (fun v => f v * W v) (Icc t s) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (f' := G) (convex_Icc ..)
      (fun _ hr => (hd' _ hr).continuousWithinAt)
      (fun _ hr => (hd' _ (interior_subset hr)).mono interior_subset)
      (fun r hr => mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hp r (interior_subset hr)))
        (exp_pos _).le)
  have hh := hm (left_mem_Icc.mpr hs.1) (right_mem_Icc.mpr hs.1) hs.1
  have hz : W t = 1 := by simp [W,centerDeparture]
  change f s * W s ≤ f t * W t at hh
  rw [hz,mul_one,mul_comm] at hh
  unfold W at hh
  rw [Real.exp_neg,inv_mul_le_iff₀ (exp_pos _)] at hh
  exact hh

private theorem center_bound {c x y : ℝ} (hL : 1 ≤ L) :
    |(L-c)*(2*x*y)| ≤ |c-L| / √L * (y^2 + L*x^2) := by
  have hL' := zero_lt_one.trans_le hL
  have hs : √L * |2*x*y| ≤ y^2 + L*x^2 := by
    rw [← abs_of_nonneg (sqrt_nonneg L),← abs_mul,abs_le]
    have he : (√L*x)^2 = L*x^2 := by rw [mul_pow,sq_sqrt hL'.le]
    constructor <;> linarith only [he,sq_nonneg (y-√L*x),sq_nonneg (y+√L*x)]
  rw [abs_mul,abs_sub_comm L c]
  conv_lhs => rw [← div_mul_cancel₀ |c-L| (sqrt_pos.mpr hL').ne',mul_assoc]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

/-- The reference may vary from one interval to the next. -/
theorem centered_integral_compare (h : X.Valid T) (hL : 1 ≤ L)
    (ht : t ∈ Ico 0 T) (hs : s ∈ Ico t T) (n : ℕ) :
    X.e n s ≤ exp (freq n * centerDeparture X L t s) * (L * X.e n t) := by
  let f := fun r => X.p n r^2 + L * (freq n * X.q n r)^2
  let g := fun r => freq n * ((L-X.c r) * (2 * (freq n * X.q n r) * X.p n r))
  have hd (r : ℝ) (hr : r ∈ Icc t s) : HasDerivWithinAt f (g r) (Icc t s) r := by
    have hr' : r ∈ Ico 0 T := ⟨ht.1.trans hr.1,hr.2.trans_lt hs.2⟩
    have hsub : Icc t s ⊆ Ici 0 := fun _ h₁ => ht.1.trans h₁.1
    apply ((((h.dp n _ hr').fun_pow 2).fun_add
      ((((h.dq n _ hr').const_mul (freq n)).fun_pow 2).const_mul L)).mono hsub).congr_deriv
    unfold g
    push_cast
    ring
  have hp (r : ℝ) (_ : r ∈ Icc t s) : g r ≤ freq n * (|X.c r-L| / √L) * f r := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (center_bound hL)) (freq_pos n).le
  have hb (r : ℝ) : X.e n r ≤ f r ∧ f r ≤ L * X.e n r := by
    unfold f Flow.e
    rw [← mul_pow]
    constructor <;> linarith only [le_mul_of_one_le_left (sq_nonneg (X.p n r)) hL,
      le_mul_of_one_le_left (sq_nonneg (freq n * X.q n r)) hL]
  exact ((hb s).1.trans (weighted_growth h ht hs hd hp)).trans
    (mul_le_mul_of_nonneg_left (hb t).2 (exp_pos _).le)

#print axioms centerDeparture_le
#print axioms centered_integral_compare

end Kirchhoff.Sharp
