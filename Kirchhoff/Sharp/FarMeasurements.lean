module

public import Kirchhoff.Sharp.FarGeometric
public import Kirchhoff.Sharp.FarReference

@[expose] public section

/-!
# Integer counts and measured integrals on one period

The variation in the duration profile is estimated by one difference
between the first point of the block and the first point of the next.
The integer and flight errors have a geometric estimate with the frequency
of the mode under test as the origin.
-/

noncomputable section
namespace Kirchhoff.Gevrey.FarBlock

open Cascade Cascade.Trial Finset Averaging
open MeanTransfer.Path (cut)

variable {a J W Z Y M d : ℝ} {L : Shift} {N P e j l k m : ℕ}
  {w : ℕ → ℕ} {T I F : ℕ → ℝ}

/-- Y is the tested frequency divided by the common integer dilation.
Z is the coefficient in its upper bound relative to its own label. -/
structure Clock (a J W Z Y : ℝ) (L : Shift) (N l : ℕ) (w : ℕ → ℕ) : Prop where
  growth : 1 < a
  ratio : 1 < a * L.d
  scale : 1 ≤ J
  window : 0 ≤ W
  major : 0 ≤ Z
  frequency : 0 ≤ Y
  bound : Y ≤ Z * a^l
  round : ∀ m ≤ 4*N, |(w m : ℝ) - J^2 * a^(m/4) * L.w (m/4)| ≤ W

def rate (a Y : ℝ) (e : ℕ) : ℝ := Y / a^(e/4)

def costUnit (a W Z : ℝ) := (W+1+a)*Z

def fluctuation (a J : ℝ) (L : Shift) (l P j : ℕ) :=
  (a⁻¹)^(j-l) + J^2 * a^l * (L.w j - L.w (j+P))

def costFactor (a W Z M : ℝ) (P : ℕ) :=
  (4*P : ℕ) * (3 * (costUnit a W Z * M^2))

def timeFactor (a W Z M : ℝ) (P : ℕ) :=
  2 * costFactor a W Z M P + Z * ((4*P : ℕ) * ((1+a)*M))

def observedEdge (a Y : ℝ) (w : ℕ → ℕ) (F : ℕ → ℝ) (e : ℕ) :=
  rate a Y e * ∑ i ∈ range (Trial.length w e), F (offset w e+i)

def observed (a Y : ℝ) (w : ℕ → ℕ) (F : ℕ → ℝ) (P j : ℕ) :=
  ∑ r ∈ range (4*P), observedEdge a Y w F (4*j+r)

theorem costUnit_nonneg (ha : 1 < a) (hW : 0 ≤ W) (hZ : 0 ≤ Z) : 0 ≤ costUnit a W Z := by
  have ha₀ := zero_lt_one.trans ha
  unfold costUnit
  positivity

theorem costFactor_nonneg (ha : 1 < a) (hW : 0 ≤ W) (hZ : 0 ≤ Z) (M : ℝ) (P : ℕ) :
    0 ≤ costFactor a W Z M P := by
  have hc := costUnit_nonneg ha hW hZ
  unfold costFactor
  positivity

theorem timeFactor_nonneg (ha : 1 < a) (hW : 0 ≤ W) (hZ : 0 ≤ Z) (hm : 0 ≤ M) (P : ℕ) :
    0 ≤ timeFactor a W Z M P := by
  have hc := costFactor_nonneg ha hW hZ M P
  have ha₀ := zero_lt_one.trans ha
  unfold timeFactor
  positivity

theorem fluctuation_nonneg (ha : 1 < a) (J : ℝ) (L : Shift) (l P j : ℕ) :
    0 ≤ fluctuation a J L l P j := by
  have ha₀ := zero_lt_one.trans ha
  have hw := sub_nonneg.mpr (L.decreasing (Nat.le_add_right j P))
  unfold fluctuation
  positivity

theorem Readings.abs_time (h : Readings N w T I M d) (hk : k < cut w N) :
    |T k| ≤ M^2 := by
  rw [abs_of_pos (h.pos.trans_le (h.time k hk).1), sq]
  exact (h.time k hk).2.trans (le_mul_of_one_le_right h.positive.le h.one)

theorem Readings.abs_integral (h : Readings N w T I M d) (hk : k < cut w N) :
    |I k| ≤ M^2 := by
  have ht := h.pos.trans_le (h.time k hk).1
  have hi := (mul_pos (inv_pos.mpr h.positive) ht).trans_le (h.integral k hk).1
  rw [abs_of_pos hi, sq]
  exact (h.integral k hk).2.trans (mul_le_mul_of_nonneg_left (h.time k hk).2 h.positive.le)

namespace Clock

variable (h : Clock a J W Z Y L N l w)
include h

theorem a_pos : 0 < a := zero_lt_one.trans h.growth

theorem rate_nonneg (e : ℕ) : 0 ≤ rate a Y e :=
  div_nonneg h.frequency (pow_nonneg h.a_pos.le _)

theorem rate_le (hl : l ≤ j) (he : j ≤ e/4) :
    rate a Y e ≤ Z * (a⁻¹)^(j-l) := by
  have ha := h.a_pos
  unfold rate
  apply (div_le_iff₀ (by positivity : 0 < a^(e/4))).mpr
  apply h.bound.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ h.major
  exact (FarSum.shift_power ha hl).symm.le.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.growth.le he) (by positivity))

theorem unit_ge_one (j : ℕ) : 1 ≤ J^2 * a^j * L.w j := by
  rw [mul_assoc]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h.scale)
    ((one_le_pow₀ h.ratio.le).trans (Shift.geometric_floor h.growth h.ratio j))

theorem fluctuation_le (hl : l ≤ j) (P : ℕ) :
    fluctuation a J L l P j ≤ 2 * (J^2 * a^l * L.w j) := by
  have ha := h.a_pos
  have he : (a⁻¹)^(j-l) ≤ J^2 * a^l * L.w j := by
    apply (le_mul_of_one_le_right (by positivity : 0 ≤ (a⁻¹)^(j-l)) (h.unit_ge_one j)).trans_eq
    rw [show (a⁻¹)^(j-l) * (J^2 * a^j * L.w j) =
      J^2 * ((a⁻¹)^(j-l) * a^j) * L.w j by ring, FarSum.shift_power ha hl]
  rw [fluctuation, two_mul]
  exact add_le_add he (mul_le_mul_of_nonneg_left (sub_le_self _ (L.positive _).le)
    (by positivity))

theorem rate_charge (hl : l ≤ j) (he : j ≤ e/4) (P : ℕ) :
    rate a Y e ≤ costUnit a W Z * fluctuation a J L l P j := by
  have ha := h.a_pos
  have hW := h.window
  have hw := sub_nonneg.mpr (L.decreasing (Nat.le_add_right j P))
  apply (h.rate_le hl he).trans
  unfold costUnit fluctuation
  exact mul_le_mul (le_mul_of_one_le_left h.major (by linarith only [hW,ha]))
    (le_add_of_nonneg_right (by positivity)) (by positivity)
    (costUnit_nonneg h.growth h.window h.major)

/-- This bound applies to both incident marks, including one at the start
of the next generation. -/
theorem weighted_count {q : ℝ} (hl : l ≤ j) (he : j ≤ e/4)
    (hm : m ≤ 4*N) (hm₀ : j ≤ m/4) (hm₁ : m/4 ≤ j+P)
    (hq : 0 ≤ q) (hq' : q ≤ a) (hpow : a^(e/4) * q = a^(m/4)) :
    |rate a Y e * (w m : ℝ) - Y * J^2 * L.w j * q| ≤
      costUnit a W Z * fluctuation a J L l P j := by
  have ha := h.a_pos
  have hY := h.frequency
  have hZ := h.major
  have hW := h.window
  have hz := costUnit_nonneg h.growth h.window h.major
  have heq : rate a Y e * (w m : ℝ) - Y * J^2 * L.w j * q =
      rate a Y e * ((w m : ℝ) - J^2 * a^(m/4) * L.w (m/4)) -
        Y * J^2 * q * (L.w j - L.w (m/4)) := by
    rw [← hpow, rate]
    field_simp
    ring
  have h₀ : rate a Y e * W ≤ costUnit a W Z * (a⁻¹)^(j-l) := by
    apply (mul_le_mul_of_nonneg_right (h.rate_le hl he) hW).trans
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right
      ((mul_comm Z W).le.trans (mul_le_mul_of_nonneg_right
        (by linarith only [ha] : W ≤ W+1+a) hZ)) (by positivity)
  have h₁ : Y * J^2 * q ≤ costUnit a W Z * (J^2 * a^l) := by
    calc
      _ ≤ Z * a^l * J^2 * a := mul_le_mul
        (mul_le_mul_of_nonneg_right h.bound (sq_nonneg _)) hq' hq (by positivity)
      _ = a * Z * (J^2 * a^l) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith only [hW] : a ≤ W+1+a) hZ) (by positivity)
  have hw := sub_nonneg.mpr (L.decreasing hm₀)
  rw [heq]
  apply (abs_sub ..).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (h.rate_nonneg _), abs_of_nonneg hw,
    abs_of_nonneg (by positivity : 0 ≤ Y * J^2 * q), fluctuation, mul_add,
    ← mul_assoc (costUnit a W Z)]
  exact add_le_add
    ((mul_le_mul_of_nonneg_left (h.round m hm) (h.rate_nonneg _)).trans h₀)
    (mul_le_mul h₁ (sub_le_sub_left (L.decreasing hm₁) _) hw (mul_nonneg hz (by positivity)))

end Clock

theorem halfMean_bound (hf : ∀ k < cut w N, |F k| ≤ M^2) (he : e < 4*N)
    {out : Bool} (hn : 0 < count w e out) : |halfMean w F e out| ≤ M^2 := by
  rw [abs_le]
  exact ⟨le_average hn fun _ hi => (abs_le.mp (hf _ (half_valid he hi))).1,
    average_le hn fun _ hi => (abs_le.mp (hf _ (half_valid he hi))).2⟩

theorem halfMean_count (F : ℕ → ℝ) {out : Bool} (hn : 0 < count w e out) :
    (count w e out : ℝ) * halfMean w F e out =
      ∑ i ∈ range (count w e out), F (start w e out + i) := by
  have hn' : 0 < (count w e out : ℝ) := by exact_mod_cast hn
  rw [halfMean, average, mul_div_cancel₀ _ hn'.ne']

theorem observedEdge_eq (h : Readings N w T I M d) (a Y : ℝ) (F : ℕ → ℝ) (he : e < 4*N) :
    observedEdge a Y w F e =
      rate a Y e * (w e : ℝ) * halfMean w F e true + rate a Y e * F (offset w e + w e)
      + rate a Y e * (w (e+1) : ℝ) * halfMean w F e false := by
  rw [observedEdge, Trial.length, sum_range_add, sum_range_succ, mul_add, mul_add]
  have h₀ := halfMean_count F (h.count_pos he true)
  have h₁ := halfMean_count F (h.count_pos he false)
  simp only [count, start, Bool.false_eq_true, ite_true, ite_false] at h₀ h₁
  rw [mul_assoc, h₀, mul_assoc _ (↑(w (e+1)) : ℝ), h₁]
  simp only [← Nat.add_assoc]

namespace Clock

variable (h : Clock a J W Z Y L N l w) (hr : Readings N w T I M d)
include h hr

theorem edge_error (hf : ∀ k < cut w N, |F k| ≤ M^2) (hl : l ≤ j)
    (hj : j+P ≤ N) (he₀ : 4*j ≤ e) (he₁ : e < 4*(j+P)) :
    |observedEdge a Y w F e - Y * J^2 * L.w j * edgeValue a w F e| ≤
      3 * (costUnit a W Z * M^2) * fluctuation a J L l P j := by
  have he : e < 4*N := by omega
  have hge : j ≤ e/4 := by omega
  have h₀ := h.weighted_count (P := P) (m := e) hl hge he.le hge (by omega)
    zero_le_one h.growth.le (mul_one _)
  rw [mul_one] at h₀
  have h₁ := h.weighted_count (P := P) (m := e+1) hl hge he (by omega) (by omega)
    (zero_le_one.trans (weight_bounds h.growth e).1) (weight_bounds h.growth e).2
    (weight_pow a e)
  have hc : offset w e + w e < cut w N := by
    apply lt_of_lt_of_le _ ((offset_strictMono w).monotone (show e+1 ≤ 4*N from he))
    rw [offset_succ, Trial.length]
    omega
  have hp := mul_nonneg (costUnit_nonneg h.growth h.window h.major)
    (fluctuation_nonneg h.growth J L l P j)
  rw [observedEdge_eq hr a Y F he, edgeValue]
  have hid (x y z f g b q : ℝ) : x * f + z + y * g - b * (f + q * g) =
      (x-b) * f + z + (y-b*q) * g := by ring
  rw [hid]
  apply (abs_add_le ..).trans
  apply (add_le_add (abs_add_le ..) le_rfl).trans
  rw [abs_mul, abs_mul (rate a Y e), abs_mul, abs_of_nonneg (h.rate_nonneg _)]
  apply (add_le_add (add_le_add
    (mul_le_mul h₀ (halfMean_bound hf he (hr.count_pos he true)) (abs_nonneg _) hp)
    (mul_le_mul (h.rate_charge hl hge P) (hf _ hc) (abs_nonneg _) hp))
    (mul_le_mul h₁ (halfMean_bound hf he (hr.count_pos he false)) (abs_nonneg _) hp)).trans_eq
  ring

theorem observed_error (hf : ∀ k < cut w N, |F k| ≤ M^2) (hl : l ≤ j) (hj : j+P ≤ N) :
    |observed a Y w F P j - Y * J^2 * L.w j * model a w F P j| ≤
      costFactor a W Z M P * fluctuation a J L l P j := by
  unfold observed model
  rw [Finset.mul_sum, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum (s := range (4*P)) (fun r hmem =>
    h.edge_error hr hf hl hj (Nat.le_add_right _ r) (by have := mem_range.mp hmem; omega))).trans_eq
  rw [sum_const, card_range, nsmul_eq_mul, costFactor, mul_assoc (↑(4*P) : ℝ)]

theorem observed_time (hl : l ≤ j) (hP : 0 < P) (hj : j+P ≤ N) :
    observed a Y w T P j ≤ timeFactor a W Z M P * (J^2 * a^l * L.w j) := by
  have ht := h.observed_error hr (fun _ hk => hr.abs_time hk) hl hj
  have hd := (hr.model_time h.growth hP hj).2
  have hp := (hr.pos.trans_le (hr.model_time h.growth hP hj).1).le
  have ha := h.a_pos
  have hZ := h.major
  have hw := L.positive j
  have h₀ := costFactor_nonneg h.growth h.window h.major M P
  have h₁ : Y * J^2 * L.w j ≤ Z * a^l * J^2 * L.w j :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.bound (sq_nonneg _)) hw.le
  apply (sub_le_iff_le_add.mp ((le_abs_self _).trans ht)).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left (h.fluctuation_le hl P) h₀)
    (mul_le_mul h₁ hd hp (by positivity))).trans_eq
  unfold timeFactor
  ring

theorem observed_offset (hl : l ≤ j) (hP : 0 < P) (hj : j+P ≤ N) :
    |reference a w T I P j * observed a Y w T P j - observed a Y w I P j| ≤
      (M+1) * costFactor a W Z M P * fluctuation a J L l P j := by
  have ht := h.observed_error hr (fun _ hk => hr.abs_time hk) hl hj
  have hi := h.observed_error hr (fun _ hk => hr.abs_integral hk) hl hj
  have hb := hr.admissible h.growth hP hj
  have hx : |reference a w T I P j| ≤ M := (abs_of_pos (hb.pos hr.one)).le.trans hb.2
  have heq : reference a w T I P j * observed a Y w T P j - observed a Y w I P j =
      reference a w T I P j * (observed a Y w T P j - Y * J^2 * L.w j * model a w T P j) -
      (observed a Y w I P j - Y * J^2 * L.w j * model a w I P j) := by
    rw [← hr.cancel h.growth hP hj]
    ring
  rw [heq]
  apply (abs_sub ..).trans
  rw [abs_mul]
  apply (add_le_add (mul_le_mul hx ht (abs_nonneg _) hr.positive.le) hi).trans_eq
  ring

end Clock
end Kirchhoff.Gevrey.FarBlock

#print axioms Kirchhoff.Gevrey.FarBlock.Clock.observed_time
#print axioms Kirchhoff.Gevrey.FarBlock.Clock.observed_offset
