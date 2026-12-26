module

public import Kirchhoff.Sharp.AsymptoticModal

@[expose] public section

/-!
# A compensated moment for arbitrary weights on the spectrum

Set y = n max(1, φ(n)). The squared frequency divided by y log(e+y)
gives a convergent moment without any positivity, monotonicity or growth
assumption on φ. The sharp modal estimate bounds the second moment by
this moment times the integrated mass and its logarithm.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

def spectralCost (φ : ℝ → ℝ) (x : ℝ) : ℝ := x * max 1 (φ x)

def compensation (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  x^2 / (spectralCost φ x * log (exp 1 + spectralCost φ x))

def compensatedMoment (X : Flow) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑' n, compensation φ (freq n) * X.e n t

variable {X : Flow} {T t z c d : ℝ} {φ : ℝ → ℝ}

private theorem cost_one (φ : ℝ → ℝ) (n : ℕ) : 1 ≤ spectralCost φ (freq n) :=
  one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg n))
    (le_max_left _ _)

private theorem cost_log_one {y : ℝ} (hy : 0 < y) : 1 ≤ log (exp 1 + y) :=
  (le_log_iff_exp_le (by positivity)).mpr (le_add_of_nonneg_right hy.le)

theorem compensatedMoment_hasSum (hv : X.Valid T) (φ : ℝ → ℝ) (ht : t ∈ Ico 0 T) :
    HasSum (fun n => compensation φ (freq n) * X.e n t) (compensatedMoment X φ t) := by
  apply Summable.hasSum
  refine Summable.of_nonneg_of_le ?_ ?_ (hv.mass t ht).summable
  · intro n
    have hy := zero_lt_one.trans_le (cost_one φ n)
    have hl := zero_lt_one.trans_le (cost_log_one hy)
    exact mul_nonneg (div_nonneg (sq_nonneg _) (mul_pos hy hl).le) (X.e_nonneg ..)
  · intro n
    have hy := cost_one φ n
    exact mul_le_mul_of_nonneg_right (div_le_self (sq_nonneg _)
      (one_le_mul_of_one_le_of_one_le hy (cost_log_one (zero_lt_one.trans_le hy))))
      (X.e_nonneg ..)

private theorem clamp_tail (hv : X.Valid T) (hw : TailData X φ d) :
    TailData X (fun x => max 1 (φ x)) d := by
  unfold TailData at hw
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (X.e_nonneg ..))
    (fun n => ?_) (((hv.mass 0 hv.zero).summable.mul_left (exp d)).add hw)
  have he := X.e_nonneg n 0
  dsimp only
  rcases le_total (φ (freq n)) 1 with h|h
  · rw [max_eq_left h, mul_one]
    apply le_trans _ (le_add_of_nonneg_right (by positivity))
    exact le_of_eq (by ring)
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (by positivity)

private theorem cost_log_bound (hz : 0 < z) (hzc : z < c) :
    ∀ᶠ F : ℝ in atTop, ∀ y > 0, c*y ≤ F → z*(y*log (exp 1+y)) ≤ F * log F := by
  have hc := hz.trans hzc
  filter_upwards [eventually_gt_atTop 1,
    tendsto_log_atTop.eventually (eventually_ge_atTop (z*log (exp 1+1/c)/(c-z)))]
    with F hF hl y hy h
  have hf := zero_lt_one.trans hF
  have hm : exp 1 + y ≤ (exp 1+1/c)*F := by
    rw [add_mul, one_div, inv_mul_eq_div]
    exact add_le_add (le_mul_of_one_le_right (exp_pos _).le hF.le) ((le_div_iff₀' hc).mpr h)
  have hu := Real.log_le_log (by positivity) hm
  rw [Real.log_mul (by positivity) hf.ne'] at hu
  have hv : z * log (exp 1+y) ≤ c * log F := by
    linarith only [mul_le_mul_of_nonneg_left hu hz.le, (div_le_iff₀' (sub_pos.mpr hzc)).mp hl]
  linarith only [mul_le_mul_of_nonneg_left hv hy.le,
    mul_le_mul_of_nonneg_right h (log_pos hF).le]

/-- The coefficient z can approach twice the exponent of the summable
tail. Frequencies are compared one at a time with no monotone envelope. -/
theorem compensated_split (hv : X.Valid T) (hu : X.Unbounded T)
    (hw : TailData X φ d) (hz : 0 < z) (hz' : z < 2*d) :
    ∃ A ≥ 0, ∀ᶠ t in 𝓝[<] T, z * X.M2 t ≤
      X.F t * log (X.F t) * compensatedMoment X φ t + A := by
  obtain ⟨c,hzc,hc'⟩ := exists_between hz'
  have hc := hz.trans hzc
  have hd : 0 < d := by linarith only [hc,hc']
  have htail := clamp_tail hv hw
  unfold TailData at htail
  let W := fun n => freq n ^ 2 * exp (d * max 1 (φ (freq n))) * X.e n 0
  have hw₀ (n : ℕ) : 0 ≤ W n := mul_nonneg (by positivity) (X.e_nonneg ..)
  have hC := zero_lt_one.trans_le hv.C_ge
  have hf := cumulative_diverges hv hu
  have hq := (modal_ratio hv hu).eventually_lt_const
    (show 1/2 < d/c from (lt_div_iff₀ hc).mpr (by linarith only [hc']))
  refine ⟨z * X.C * ∑' n, W n, mul_nonneg (by positivity) (tsum_nonneg hw₀), ?_⟩
  filter_upwards [Ico_mem_nhdsLT hv.positive, hq, hf.eventually (eventually_gt_atTop 1),
    hf.eventually (cost_log_bound hz hzc)] with t ht hq' hF hb
  have hf' := zero_lt_one.trans hF
  have hl := log_pos hF
  have hs := ((compensatedMoment_hasSum hv φ ht).mul_left (X.F t * log (X.F t))).add
    (htail.hasSum.mul_left (z * X.C))
  have hm := (hv.mass t ht).mul_left z
  rw [← hs.tsum_eq, ← hm.tsum_eq]
  refine hm.summable.tsum_le_tsum (fun n => ?_) hs.summable
  change z * (freq n^2 * X.e n t) ≤
    X.F t * log (X.F t) * (compensation φ (freq n) * X.e n t) + z * X.C * W n
  have hx := freq_pos n
  have hy := zero_lt_one.trans_le (cost_one φ n)
  have h₁ := zero_lt_one.trans_le (cost_log_one hy)
  have h₀ := X.e_nonneg n t
  rcases le_total (c * spectralCost φ (freq n)) (X.F t) with hn|hn
  · apply le_trans _ (le_add_of_nonneg_right (mul_nonneg (by positivity) (hw₀ n)))
    rw [← mul_assoc z, ← mul_assoc _ (compensation _ _)]
    apply mul_le_mul_of_nonneg_right _ h₀
    rw [compensation, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (hb _ hy hn) (sq_nonneg (freq n))]
  · apply le_trans _ (le_add_of_nonneg_left (by unfold compensation; positivity))
    have hq'' : (|X.b 0| + |X.b t| + X.F t) / (2 * freq n) ≤ d * max 1 (φ (freq n)) := by
      rw [← div_div, div_le_iff₀ hx]
      have hm' := mul_le_mul_of_nonneg_left hn (div_pos hd hc).le
      apply (((div_lt_iff₀ hf').mp hq').le.trans hm').trans_eq
      unfold spectralCost
      field_simp
    have he := (hv.sharp_bound n ht).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr hq'') (mul_nonneg hC.le (X.e_nonneg ..)))
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (sq_nonneg _)) hz.le).trans_eq
    unfold W
    ring

#print axioms compensatedMoment_hasSum
#print axioms compensated_split

end Kirchhoff.Sharp
