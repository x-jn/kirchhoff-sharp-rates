module

public import Kirchhoff.Numerals
public import Kirchhoff.Sharp.Threshold
public import Kirchhoff.Sharp.IntegralPeak
public import Kirchhoff.Sharp.NecessaryClock

@[expose] public section

/-!
# Growth of the weighted energy at each admissible positive radius

The full set of admissible radii stays constant on the open time strip.
For the sharp power-logarithmic rate we can quantify how the value of
each weighted energy tends to infinity, even at a convergent endpoint.
This uses the second moment, the conserved energy and the modal estimate.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Filter Set Necessary
open scoped Topology

section
attribute [local instance] Kirchhoff.numeralTwo

/-- The sum is used together with the corresponding `Data` assertion. -/
def weightedEnergy (φ : ℝ → ℝ) (r : ℝ) (f g : ℝ → ℝ) : ℝ :=
  ∑' n : ℕ, exp (2*r*φ (freq n)) * (freq n ^ 2 * coeff f n ^ 2 + coeff g n ^ 2)

end

namespace Weighted

variable {X : Flow} {φ : ℝ → ℝ} {T t γ b r N Y : ℝ}

def term (X : Flow) (φ : ℝ → ℝ) (r t : ℝ) (n : ℕ) :=
  exp (2*r*φ (freq n)) * X.e n t

theorem term_nonneg (X : Flow) (φ : ℝ → ℝ) (r t : ℝ) (n : ℕ) :
    0 ≤ term X φ r t n :=
  mul_nonneg (exp_pos _).le (X.e_nonneg ..)

/-- Frequency cutoff for the weighted sum. The initial high modes are
charged at the identical radius. -/
theorem upper (hv : X.Valid T) (ht : t ∈ Ico 0 T)
    (h₀ : Summable (term X φ r 0)) (hw : Summable (term X φ r t))
    (hr : 0 < r) (hN : 0 < N) (hu : ∀ n, freq n ≤ N → φ (freq n) ≤ φ N)
    (hy : 2*r*φ N ≤ Y) (hF : |X.b 0| + X.F t ≤ Y * N) :
    (∑' n, term X φ r t n) ≤ exp Y * (X.E + X.C * ∑' n, term X φ r 0 n) := by
  have hc := zero_lt_one.trans_le hv.C_ge
  have hsum := ((hv.energy t ht).add (h₀.hasSum.mul_left X.C)).mul_left (exp Y)
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add_left
    (sub_le_self X.E (by positivity : 0 ≤ (X.c t - 1)^2 / 2)) _) (exp_pos Y).le)
  rw [← hsum.tsum_eq]
  refine hw.tsum_le_tsum (fun n => ?_) hsum.summable
  change term X φ r t n ≤ exp Y * (X.e n t + X.C * term X φ r 0 n)
  rw [mul_add]
  rcases le_total (freq n) N with hn | hn
  · apply le_trans _ (le_add_of_nonneg_right
      (mul_nonneg (exp_pos _).le (mul_nonneg hc.le (term_nonneg ..))))
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      ((mul_le_mul_of_nonneg_left (hu n hn) (by positivity : 0 ≤ 2*r)).trans hy))
      (X.e_nonneg ..)
  · have hq := add_nonneg (abs_nonneg (X.b 0)) (hv.F_nonneg ht)
    have hbound := (div_le_div_of_nonneg_left hq hN hn).trans ((div_le_iff₀ hN).mpr hF)
    apply le_trans _ (le_add_of_nonneg_left (mul_nonneg (exp_pos _).le (X.e_nonneg ..)))
    have hh := (hv.coarse_bound n ht).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr hbound) (mul_nonneg hc.le (X.e_nonneg ..)))
    apply (mul_le_mul_of_nonneg_left hh (exp_pos (2*r*φ (freq n))).le).trans_eq
    unfold term
    ring

/-- If the second moment exceeds the total contribution of the low
frequencies by one, there is exponential weighted energy above the cut. -/
theorem lower (hv : X.Valid T) (ht : t ∈ Ico 0 T)
    (hw : Summable (term X φ r t)) (hr : 0 < r)
    (hhigh : ∀ n, N ≤ freq n → freq n ^ 2 ≤ exp (r * φ (freq n)) ∧ φ N ≤ φ (freq n))
    (hm : X.E * N^2 + 1 ≤ X.M2 t) :
    exp (r * φ N) ≤ ∑' n, term X φ r t n := by
  have hsum := ((hv.energy t ht).mul_right (N^2)).add (hw.hasSum.mul_left (exp (-(r * φ N))))
  have hu : X.M2 t ≤ X.E * N^2 + exp (-(r * φ N)) * ∑' n, term X φ r t n := by
    apply le_trans _ (add_le_add_left (mul_le_mul_of_nonneg_right
      (sub_le_self X.E (by positivity : 0 ≤ (X.c t - 1)^2 / 2)) (sq_nonneg N)) _)
    rw [← (hv.mass t ht).tsum_eq, ← hsum.tsum_eq]
    refine (hv.mass t ht).summable.tsum_le_tsum (fun n => ?_) hsum.summable
    change freq n ^ 2 * X.e n t ≤ X.e n t * N^2 + exp (-(r * φ N)) * term X φ r t n
    rcases le_total (freq n) N with hn | hn
    · apply le_trans _ (le_add_of_nonneg_right (mul_nonneg (exp_pos _).le (term_nonneg ..)))
      rw [mul_comm _ (X.e n t)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (freq_pos _).le hn 2) (X.e_nonneg ..)
    · obtain ⟨h₁,h₂⟩ := hhigh n hn
      apply le_trans _ (le_add_of_nonneg_left (mul_nonneg (X.e_nonneg ..) (sq_nonneg _)))
      rw [term, ← mul_assoc, ← exp_add]
      apply mul_le_mul_of_nonneg_right _ (X.e_nonneg ..)
      apply h₁.trans
      exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left h₂ hr.le])
  have hone := le_of_add_le_add_left (hm.trans hu)
  rw [exp_neg, le_inv_mul_iff₀ (exp_pos _), mul_one] at hone
  exact hone

/-- A single sufficiently large cutoff handles both directions.
The maximum on the initial finite interval is absorbed explicitly. -/
theorem cutoff (hγ : 0 < γ) (b : ℝ) (hr : 0 < r) :
    ∀ᶠ N : ℝ in atTop,
      (∀ n, freq n ≤ N → weight γ b (freq n) ≤ weight γ b N) ∧
      ∀ n, N ≤ freq n → freq n ^ 2 ≤ exp (r * weight γ b (freq n)) ∧
        weight γ b N ≤ weight γ b (freq n) := by
  obtain ⟨x₀, _, hm⟩ := weight_mono hγ b
  obtain ⟨k,hk⟩ := exists_nat_gt x₀
  obtain ⟨C,hC⟩ := ((Finset.range k).finite_toSet.image (fun n => weight γ b (freq n))).bddAbove
  obtain ⟨D,hD⟩ := eventually_atTop.mp (weight_dominate hγ b (2/r))
  filter_upwards [eventually_ge_atTop x₀, eventually_ge_atTop D,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop C), weight_dominate hγ b 1]
    with N hN hd hlog hweight
  constructor
  · intro n hn
    rcases lt_or_ge (freq n) x₀ with hx | hx
    · have hnk : n < k := Nat.cast_lt.mp
        ((le_add_of_nonneg_right zero_le_one : (n:ℝ) ≤ freq n).trans_lt (hx.trans hk))
      have hf : weight γ b (freq n) ≤ C := hC (mem_image_of_mem _ (Finset.mem_range.mpr hnk))
      rw [one_mul] at hweight
      exact hf.trans (hlog.trans hweight)
    exact hm hx hN hn
  · intro n hn
    refine ⟨?_, hm hN (hN.trans hn) hn⟩
    rw [← Real.log_le_log_iff (by have := freq_pos n; positivity) (exp_pos _), log_exp,
      log_pow, Nat.cast_ofNat]
    have hl := hD (freq n) (hd.trans hn)
    rw [div_mul_eq_mul_div, div_le_iff₀' hr] at hl
    exact hl

theorem h_rate_tendsto (hγ : 0 < γ) (hγ' : γ < 1) (b : ℝ) :
    Tendsto (fun h => h * rate γ b h) (𝓝[>] (0:ℝ)) atTop := by
  have hp := sub_pos.mpr hγ'
  apply (profileTime_tendsto (div_pos hγ hp) (b/(1-γ))).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hx : 0 < h := hh
  rw [profileTime, rate, ← mul_assoc, mul_comm h, ← Real.rpow_add_one hx.ne',
    show -1/(1-γ) + 1 = -(γ/(1-γ)) by field_simp; ring]

theorem cutoff_scale (hγ : 0 < γ) (hγ' : γ < 1) (b : ℝ) {a : ℝ} (ha : 0 < a) :
    Comparable (𝓝[>] (0:ℝ)) (fun h => weight γ b (a * rate γ b h))
      (fun h => h * rate γ b h) := by
  have hp := sub_pos.mpr hγ'
  have ht := (weight_ratio hγ hγ' b ha).mul_const a
  refine Comparable.of_tendsto_div (a := (a^(γ-1) * (1/(1-γ) : ℝ)^b) * a) (by positivity)
    ((h_rate_tendsto hγ hγ' b).eventually (eventually_gt_atTop 0)) ?_
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin, (rate_tendsto hγ' b).eventually (eventually_gt_atTop 0)]
    with h hh hf
  have hx : 0 < h := hh
  field_simp

theorem high_mass (hv : X.Valid T) (hγ' : γ < 1)
    (hM : Comparable (𝓝[>] (0:ℝ)) (fun h => X.M (T-h)) (rate γ b)) :
    ∃ a > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), X.E * (a * rate γ b h)^2 + 1 ≤ X.M2 (T-h) := by
  obtain ⟨m,hm,_,_,h⟩ := hM
  let a := √(m^2/(2*(|X.E|+1)))
  have ha : 0 < a := by unfold a; positivity
  have hs : (|X.E|+1) * a^2 = m^2/2 := by
    unfold a
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have hd : 0 < m^2 - X.E*a^2 := by
    linarith only [hs, sq_pos_of_pos hm, mul_le_mul_of_nonneg_right
      (show X.E ≤ |X.E|+1 by linarith [le_abs_self X.E]) (sq_nonneg a)]
  have ht := ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    (rate_tendsto hγ' b)).const_mul_atTop hd
  refine ⟨a, ha, ?_⟩
  filter_upwards [h, Ioo_mem_nhdsGT hv.positive, ht.eventually (eventually_ge_atTop 1),
    (rate_tendsto hγ' b).eventually (eventually_gt_atTop 0)] with h hh hT he hf
  have ht' : T-h ∈ Ico 0 T := ⟨(sub_pos.mpr hT.2).le, sub_lt_self _ hT.1⟩
  have hsq := pow_le_pow_left₀ (mul_pos hm hf).le hh.1 2
  change 1 ≤ (m^2 - X.E*a^2) * rate γ b h ^ 2 at he
  rw [hv.sq ht'] at hsq
  linarith only [he,hsq]

theorem weighted_bounds (hv : X.Valid T) (hγ : 0 < γ) (hγ' : γ < 1) (hr : 0 < r)
    (hw : ∀ t ∈ Ico 0 T, Summable (term X (weight γ b) r t))
    (hM : Comparable (𝓝[>] (0:ℝ)) (fun h => X.M (T-h)) (rate γ b)) :
    Comparable (𝓝[>] (0:ℝ)) (fun h => log (∑' n, term X (weight γ b) r (T-h) n))
      (fun h => h * rate γ b h) ∧
    Tendsto (fun h => ∑' n, term X (weight γ b) r (T-h) n) (𝓝[>] (0:ℝ)) atTop := by
  let φ := weight γ b
  let f := rate γ b
  let y := fun h => h * f h
  let K := |X.E + X.C * ∑' n, term X φ r 0 n| + 1
  have hK : 0 < K := by unfold K; positivity
  have hK' : X.E + X.C * ∑' n, term X φ r 0 n ≤ K :=
    (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨a,ha,hcut⟩ := high_mass hv hγ' hM
  obtain ⟨m,hm,_,_,hmul⟩ := cutoff_scale hγ hγ' b ha
  obtain ⟨_,_,M,hM',hmain⟩ := cutoff_scale hγ hγ' b zero_lt_one
  obtain ⟨_,_,D,hD,hI⟩ := mass_primitive_remaining hv hγ hγ' hM
  let B := max (2*r*M) (|X.b 0|+D)
  have hB : 0 < B := lt_of_lt_of_le (by positivity : 0 < 2*r*M) (le_max_left ..)
  have hf : Tendsto f (𝓝[>] (0:ℝ)) atTop := rate_tendsto hγ' b
  have hy : Tendsto y (𝓝[>] (0:ℝ)) atTop := h_rate_tendsto hγ hγ' b
  have hbounds : ∀ᶠ h in 𝓝[>] (0:ℝ),
      exp (r*m*y h) ≤ ∑' n, term X φ r (T-h) n ∧
      (∑' n, term X φ r (T-h) n) ≤ exp (B*y h)*K := by
    filter_upwards [Ioo_mem_nhdsGT hv.positive, Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1),
      hf.eventually (eventually_ge_atTop 1), hy.eventually (eventually_ge_atTop 1),
      (hf.const_mul_atTop ha).eventually (cutoff hγ b hr), hf.eventually (cutoff hγ b hr),
      hcut, hmul, hmain, hI] with h hT hh hf₁ hy₁ h₁ h₂ hcut' hmul' hmain' hI'
    have ht : T-h ∈ Ico 0 T := ⟨(sub_pos.mpr hT.2).le, sub_lt_self _ hT.1⟩
    have hy₀ := zero_le_one.trans hy₁
    have hf₀ := zero_lt_one.trans_le hf₁
    constructor
    · apply le_trans _ (lower hv ht (hw _ ht) hr h₁.2 hcut')
      rw [mul_assoc]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmul'.1 hr.le)
    · apply le_trans _ (mul_le_mul_of_nonneg_left hK' (exp_pos _).le)
      apply upper hv ht (hw _ hv.zero) (hw _ ht) hr hf₀ h₂.1
      · rw [one_mul] at hmain'
        apply (mul_le_mul_of_nonneg_left hmain'.2 (by positivity : 0 ≤ 2*r)).trans
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_left ..) hy₀
      · have hsum : X.F (T-h) ≤ D * (h * f h ^ 2) := by
          rw [← profileTime_rate_sq hγ' b hh.1 hh.2, profileTime, ← neg_div]
          exact hI'.2
        apply le_trans _ (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right (2*r*M) (|X.b 0|+D)) hy₀) hf₀.le)
        have hl := le_mul_of_one_le_right (abs_nonneg (X.b 0))
          (one_le_mul_of_one_le_of_one_le hy₁ hf₁)
        exact (add_le_add hl hsum).trans_eq (by unfold y; ring)
  constructor
  · refine ⟨r*m, by positivity, B+|log K|, by positivity, ?_⟩
    filter_upwards [hbounds, hy.eventually (eventually_ge_atTop 1)] with h hbo hy₁
    have hp := (exp_pos _).trans_le hbo.1
    refine ⟨(le_log_iff_exp_le hp).mpr hbo.1, ?_⟩
    apply (log_le_log hp hbo.2).trans
    rw [log_mul (exp_pos _).ne' hK.ne', log_exp, add_mul]
    exact add_le_add le_rfl ((le_abs_self _).trans (le_mul_of_one_le_right
      (abs_nonneg _) hy₁))
  · exact tendsto_atTop_mono' _ (hbounds.mono fun _ hh => hh.1)
      (Real.tendsto_exp_atTop.comp (hy.const_mul_atTop (mul_pos hr hm)))

end Weighted

/-- A two-sided mass law forces a two-sided logarithmic law for every
weighted energy whose defining series converges at the initial time. -/
theorem weighted_log_rate {T γ b r : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (hγ : 0 < γ) (hγ' : γ < 1)
    (hr : 0 < r) (hw : Data (weight γ b) r u₀ u₁)
    (hM : Comparable (𝓝[>] (0:ℝ)) (fun h => M u (T-h)) (rate γ b)) :
    (∀ t ∈ Ico 0 T, Data (weight γ b) r (u t) (velocity u t)) ∧
    Comparable (𝓝[>] (0:ℝ)) (fun h =>
      log (weightedEnergy (weight γ b) r (u (T-h)) (velocity u (T-h))))
      (fun h => h * rate γ b h) ∧
    Tendsto (fun h => weightedEnergy (weight γ b) r (u (T-h)) (velocity u (T-h)))
      (𝓝[>] (0:ℝ)) atTop := by
  have hd : ∀ t ∈ Ico 0 T, Data (weight γ b) r (u t) (velocity u t) :=
    fun _ ht => (data_iff_initial hu ht _ _).mpr hw
  let X := Flow.physical T u
  have ht (t : ℝ) (n : ℕ) : Weighted.term X (weight γ b) r t n =
      exp (2*r*weight γ b (freq n)) *
        (freq n ^ 2 * coeff (u t) n ^ 2 + coeff (velocity u t) n ^ 2) :=
    congrArg _ (add_comm _ _)
  have hs : ∀ t ∈ Ico 0 T, Summable (Weighted.term X (weight γ b) r t) :=
    fun t h => (hd t h).congr fun n => (ht t n).symm
  have he (t : ℝ) : weightedEnergy (weight γ b) r (u t) (velocity u t) =
      ∑' n, Weighted.term X (weight γ b) r t n :=
    tsum_congr fun n => (ht t n).symm
  refine ⟨hd, ?_⟩
  simp only [he]
  exact Weighted.weighted_bounds (valid hu hT) hγ hγ' hr hs hM

#print axioms Weighted.upper
#print axioms Weighted.lower
#print axioms Weighted.cutoff_scale
#print axioms weighted_log_rate

end Kirchhoff.Sharp
