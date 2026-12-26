module

public import Kirchhoff.Sharp.NecessarySupportScale

@[expose] public section

/-!
# Quantitative nonlacunarity of the initial modes

For a singular solution whose integral grows at most at the critical
order, each sufficiently large multiplicative interval must contain
a nonzero initial mode with energy on the prescribed exponential scale.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {φ : ℝ → ℝ} {T γ b A K C r x₀ : ℝ} {p q : ℕ → ℝ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

theorem Data.mode_decay (hw : Data φ r u₀ u₁) :
    ∀ᶠ x in atTop, ∀ n, x ≤ freq n → 0 < inputEnergy u₀ u₁ n →
      2*r * φ (freq n) ≤ -log (inputEnergy u₀ u₁ n) := by
  change Summable (fun n => exp (2*r*φ (freq n)) * inputEnergy u₀ u₁ n) at hw
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hw.tendsto_atTop_zero.eventually_lt_const zero_lt_one)
  filter_upwards [eventually_ge_atTop (freq N)] with x hx n hn hp
  have hn' : N ≤ n := Nat.cast_le.mp (le_of_add_le_add_right (hx.trans hn))
  have hb := hN n hn'
  rw [← log_lt_log_iff (mul_pos (exp_pos _) hp) zero_lt_one,log_mul (exp_pos _).ne' hp.ne',
    log_exp,log_one] at hb
  linarith only [hb]

theorem Data.mode_band (hw : Data φ r u₀ u₁) (hr : 0 < r) (hp : 0 < φ x₀)
    (hm : MonotoneOn φ (Ici x₀)) (hK : 0 < K)
    (hc : ∀ᶠ x in atTop, ∃ n, x ≤ freq n ∧ 0 < inputEnergy u₀ u₁ n ∧
      freq n * max 1 (-log (inputEnergy u₀ u₁ n)) < K*x*φ x) :
    ∀ᶠ x in atTop, ∃ n, x ≤ freq n ∧ freq n < K/(2*r)*x ∧
      exp (-(K*φ x)) < inputEnergy u₀ u₁ n ∧
      inputEnergy u₀ u₁ n ≤ exp (-(2*r*φ (freq n))) := by
  filter_upwards [hw.mode_decay,hc,eventually_ge_atTop x₀] with x hd hx hx'
  obtain ⟨n,hn,he,hc'⟩ := hx
  have hwx := hp.trans_le (hm le_rfl hx' hx')
  have hφ := hm hx' (hx'.trans hn) hn
  have h₀ := freq_pos n
  have h₁ := hd n hn he
  have hr' : 0 < 2*r := by positivity
  refine ⟨n,hn,?_,?_,?_⟩
  · have hlow := ((mul_le_mul_of_nonneg_left hφ hr'.le).trans h₁).trans (le_max_right 1 _)
    have hl := (mul_le_mul_of_nonneg_left hlow h₀.le).trans_lt hc'
    rw [← mul_assoc,mul_lt_mul_iff_of_pos_right hwx] at hl
    rw [div_mul_eq_mul_div,lt_div_iff₀ hr']
    exact hl
  · have h₂ : K*x*φ x ≤ freq n * (K * φ x) := by
      rw [← mul_assoc (freq n),mul_comm (freq n)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn hK.le) hwx.le
    have hl := (mul_le_mul_of_nonneg_left (le_max_right 1 _) h₀.le).trans_lt
      (hc'.trans_le h₂)
    rw [mul_lt_mul_iff_of_pos_left h₀] at hl
    exact (exp_lt_exp.mpr (by linarith only [hl] :
      -(K*φ x) < log (inputEnergy u₀ u₁ n))).trans_eq (exp_log he)
  · exact (log_le_iff_le_exp he).mp (by linarith only [h₁])

/-- Explicit mode density for a given upper bound on the critical
integral, with a free choice of comparison scale. -/
theorem TracePair.input_density (h : TracePair T u p q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (hb : unbounded T u)
    (hγ : 0 < γ) (hγ' : γ < 1) (hr : 0 < r) (hw : Data (weight γ b) r u₀ u₁)
    (hi : ∀ᶠ y in 𝓝[>] (0:ℝ), I T u y ≤ C * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) y)
    (hA : 0 < A) (hK : 0 < K)
    (hB : C + energyDefect u p q*A^2 < 2*K*A^2 * (A^(γ-1)*(1/(1-γ):ℝ)^b)) :
    ∀ᶠ x in atTop, ∃ n, x ≤ freq n ∧ freq n < K/(2*r)*x ∧
      exp (-(K*weight γ b x)) < inputEnergy u₀ u₁ n ∧
      inputEnergy u₀ u₁ n ≤ exp (-(2*r*weight γ b (freq n))) := by
  obtain ⟨x₀,hx,hm⟩ := weight_mono hγ b
  exact hw.mode_band hr (weight_pos hx γ b) hm hK
    (h.mode_cost hu hT hb hγ hγ' hi hA hK hB)

theorem input_density_of_integral (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hb : unbounded T u) (hγ : 0 < γ) (hγ' : γ < 1) (hr : 0 < r)
    (hw : Data (weight γ b) r u₀ u₁)
    (hi : ∀ᶠ y in 𝓝[>] (0:ℝ), I T u y ≤ C * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) y) :
    ∃ K > 2*r, ∀ᶠ x in atTop, ∃ n, x ≤ freq n ∧ freq n < K/(2*r)*x ∧
      exp (-(K*weight γ b x)) < inputEnergy u₀ u₁ n ∧
      inputEnergy u₀ u₁ n ≤ exp (-(2*r*weight γ b (freq n))) := by
  obtain ⟨p,q,h⟩ := trace_pair hu hT
  have h₀ := sub_pos.mpr hγ'
  let L := (1/(1-γ):ℝ)^b
  have hL : 0 < 2*L := by unfold L; positivity
  obtain ⟨K,hK₀⟩ := exists_gt (max (2*r) ((C + energyDefect u p q)/(2*L)))
  obtain ⟨hK,hK'⟩ := max_lt_iff.mp hK₀
  refine ⟨K,hK,h.input_density hu hT hb hγ hγ' hr hw hi (A := 1) zero_lt_one
    (lt_trans (by positivity) hK) ?_⟩
  have hl := (div_lt_iff₀ hL).mp hK'
  simp only [one_pow,mul_one,Real.one_rpow,one_mul]
  unfold L at hl
  linarith only [hl]

/-- In particular, matching upper growth forces a nonzero mode on each
large multiplicative interval, with energy of the correct exponential
order. The interval length and the lower exponential coefficient can be
chosen uniformly over the starting frequency. -/
theorem input_density_of_mass (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hb : unbounded T u) (hγ : 0 < γ) (hγ' : γ < 1) (hr : 0 < r)
    (hw : Data (weight γ b) r u₀ u₁)
    (hm : ∀ᶠ y in 𝓝[>] (0:ℝ), M u (T-y) ≤ C * rate γ b y) :
    ∃ K > 2*r, ∀ᶠ x in atTop, ∃ n, x ≤ freq n ∧ freq n < K/(2*r)*x ∧
      exp (-(K*weight γ b x)) < inputEnergy u₀ u₁ n ∧
      inputEnergy u₀ u₁ n ≤ exp (-(2*r*weight γ b (freq n))) := by
  have h₀ := sub_pos.mpr hγ'
  have hk : 0 < (1+γ)/(1-γ) := by positivity
  rw [← rate_profile_eq hγ' b] at hm
  exact input_density_of_integral hu hT hb hγ hγ' hr hw
    (mass_integral_upper (valid hu hT) hk hm (lt_add_one _))

#print axioms Data.mode_band
#print axioms TracePair.input_density
#print axioms input_density_of_integral
#print axioms input_density_of_mass

end Kirchhoff.Sharp
