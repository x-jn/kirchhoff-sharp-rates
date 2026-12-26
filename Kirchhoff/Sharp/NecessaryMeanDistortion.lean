module

public import Kirchhoff.Sharp.NecessaryOscillationModes
public import Kirchhoff.Sharp.WeakTraceCentered

@[expose] public section

/-!
# Mean distortion on a terminal interval

The reference stiffness may vary with the length of the interval.
Controlling the accumulated deviation is enough to compare each
modal energy with its terminal value in both directions.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter MeasureTheory Necessary
open scoped Topology

variable {X : Flow} {T t s L ω ν : ℝ} {p q : ℕ → ℝ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

/-- Uniform bound for the best mean constant approximation on all
short terminal intervals. The comparison constant is chosen anew. -/
def MeanStiffnessRate (T : ℝ) (u : ℝ → ℝ → ℝ) (ω : ℝ) : Prop :=
  let X := Flow.physical T u
  0 ≤ ω ∧ ∀ ν > ω, ∀ᶠ y in 𝓝[>] (0:ℝ), ∃ L ∈ Icc 1 X.C,
    ∀ s ∈ Ioo (T-y) T, centerDeparture X L (T-y) s ≤ ν*y

private theorem departure_deriv (h : X.Valid T) (ht : t ∈ Ico 0 T)
    (hs : s ∈ Ico t T) {r : ℝ} (hr : r ∈ Icc t s) :
    HasDerivWithinAt (centerDeparture X L t) (|X.c r-L| / √L) (Icc t s) r := by
  have hc : ContinuousOn (fun v => |X.c v-L| / √L) (Icc t s) := by
    have hc' : ContinuousOn X.c (Icc t s) := by
      intro v hv
      exact ((h.dc v ⟨ht.1.trans hv.1,hv.2.trans_lt hs.2⟩).mono
        (show Icc t s ⊆ Ici 0 from fun _ hw => ht.1.trans hw.1)).continuousWithinAt
    exact (hc'.sub continuousOn_const).abs.div_const _
  have hi : IntervalIntegrable (fun v => |X.c v-L| / √L) volume t r :=
    (hc.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1
  have := Fact.mk hr
  exact intervalIntegral.integral_hasDerivWithinAt_right hi
    (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r) (hc r hr)

private theorem weighted_decrease {f g : ℝ → ℝ} {a : ℝ}
    (h : X.Valid T) (ht : t ∈ Ico 0 T) (hs : s ∈ Ico t T)
    (hd : ∀ r ∈ Icc t s, HasDerivWithinAt f (g r) (Icc t s) r)
    (hp : ∀ r ∈ Icc t s, -g r ≤ a * (|X.c r-L| / √L) * f r) :
    f t ≤ exp (a * centerDeparture X L t s) * f s := by
  let W := fun r => exp (a*centerDeparture X L t r)
  let G := fun r => (g r + a * (|X.c r-L| / √L) * f r) * W r
  have hd' (r : ℝ) (hr : r ∈ Icc t s) :
      HasDerivWithinAt (fun v => f v * W v) (G r) (Icc t s) r := by
    have hw : HasDerivWithinAt W (a*(|X.c r-L| / √L) * W r) (Icc t s) r := by
      rw [mul_comm]
      exact ((departure_deriv h ht hs hr).const_mul a).exp
    apply ((hd _ hr).fun_mul hw).congr_deriv
    unfold G
    ring
  have hm : MonotoneOn (fun v => f v * W v) (Icc t s) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := G) (convex_Icc ..)
      (fun _ hr => (hd' _ hr).continuousWithinAt)
      (fun _ hr => (hd' _ (interior_subset hr)).mono interior_subset)
      (fun r hr => mul_nonneg (by linarith only [hp r (interior_subset hr)])
        (exp_pos _).le)
  have hh := hm (left_mem_Icc.mpr hs.1) (right_mem_Icc.mpr hs.1) hs.1
  have hz : W t = 1 := by simp [W,centerDeparture]
  change f t * W t ≤ f s * W s at hh
  rw [hz,mul_one,mul_comm] at hh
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
theorem centered_integral_reverse (h : X.Valid T) (hL : 1 ≤ L)
    (ht : t ∈ Ico 0 T) (hs : s ∈ Ico t T) (n : ℕ) :
    X.e n t ≤ exp (freq n * centerDeparture X L t s) * (L * X.e n s) := by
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
  have hp (r : ℝ) (_ : r ∈ Icc t s) : -g r ≤ freq n * (|X.c r-L| / √L) * f r := by
    apply (neg_le_abs _).trans
    unfold g
    rw [abs_mul,abs_of_pos (freq_pos n),mul_assoc (freq n) (|X.c r-L| / √L)]
    exact mul_le_mul_of_nonneg_left (center_bound hL) (freq_pos n).le
  have hb (r : ℝ) : X.e n r ≤ f r ∧ f r ≤ L * X.e n r := by
    unfold f Flow.e
    rw [← mul_pow]
    constructor <;> linarith only [le_mul_of_one_le_left (sq_nonneg (X.p n r)) hL,
      le_mul_of_one_le_left (sq_nonneg (freq n * X.q n r)) hL]
  exact ((hb t).1.trans (weighted_decrease h ht hs hd hp)).trans
    (mul_le_mul_of_nonneg_left (hb s).2 (exp_pos _).le)

/-- An eventual mean bound controls each modal energy relative to its
terminal value. The multiplicative constant is independent of frequency. -/
theorem TracePair.compare_at_mean (h : TracePair T u p q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hm : MeanStiffnessRate T u ω) (hν : ω < ν) :
    let X := Flow.physical T u
    ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ n, X.e n (T-y) ≤ exp (ν * freq n * y) * (X.C * (p n^2 + q n^2)) ∧
      p n^2 + q n^2 ≤ exp (ν * freq n * y) * (X.C * X.e n (T-y)) := by
  intro X
  have hv := valid hu hT
  filter_upwards [hm.2 ν hν,Ioo_mem_nhdsGT hT] with y hy hy' n
  obtain ⟨L,hL,hd⟩ := hy
  have ht : T-y ∈ Ico 0 T := ⟨(sub_pos.mpr hy'.2).le,sub_lt_self _ hy'.1⟩
  have he : Tendsto (X.e n) (𝓝[<] T) (𝓝 (p n^2 + q n^2)) := by
    rw [add_comm]
    unfold X Flow.e Flow.physical
    simpa only [mul_pow] using ((h.coord n).2.pow 2).add ((h.coord n).1.pow 2)
  have aux (s : ℝ) (hs : s ∈ Ioo (T-y) T) (v : ℝ) :
      exp (freq n * centerDeparture X L (T-y) s) * (L * X.e n v) ≤
        exp (ν * freq n * y) * (X.C * X.e n v) := by
    have hl : 0 ≤ L := zero_le_one.trans hL.1
    have hb := mul_le_mul_of_nonneg_left (hd _ hs) (freq_pos n).le
    rw [← mul_assoc,mul_comm (freq n) ν] at hb
    exact mul_le_mul (exp_le_exp.mpr hb) (mul_le_mul_of_nonneg_right hL.2 (X.e_nonneg ..))
      (mul_nonneg hl (X.e_nonneg ..)) (exp_pos _).le
  constructor
  · apply ge_of_tendsto ((he.const_mul X.C).const_mul (exp (ν * freq n * y)))
    filter_upwards [Ioo_mem_nhdsLT ht.2] with s hs
    exact (centered_integral_reverse hv hL.1 ht ⟨hs.1.le,hs.2⟩ n).trans (aux s hs s)
  · apply le_of_tendsto he
    filter_upwards [Ioo_mem_nhdsLT ht.2] with s hs
    exact (centered_integral_compare hv hL.1 ht ⟨hs.1.le,hs.2⟩ n).trans (aux s hs (T-y))

#print axioms centered_integral_reverse
#print axioms TracePair.compare_at_mean

end Kirchhoff.Sharp
