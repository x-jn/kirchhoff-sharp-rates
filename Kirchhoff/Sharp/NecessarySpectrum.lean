module

public import Kirchhoff.Sharp.NecessarySupportData
public import Kirchhoff.Sharp.Threshold

@[expose] public section

/-!
# Critical normalization of the cost extracted from the data

The spectrum's own monotone cost admits all radii below one half.
At the endpoint, near-minimizers from arbitrarily high tails prevent
the summands from tending to zero. All other monotone lower costs
are bounded by this cost after multiplication by twice their radius.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {φ G : ℝ → ℝ} {T x₀ r s : ℝ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

theorem support_endpoint_failure (ha : UnboundedSupport (inputEnergy u₀ u₁)) :
    ¬ Data (supportWeight (inputEnergy u₀ u₁)) (1/2) u₀ u₁ := by
  let a := inputEnergy u₀ u₁
  intro hw
  change Summable (fun n => exp (2*(1/2)*supportWeight a (freq n)) * a n) at hw
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (hw.tendsto_atTop_zero.eventually_lt_const (exp_pos (-1)))
  obtain ⟨n,hn,hp,hc⟩ := ha.exists_lt (lt_add_one (supportCost a (freq N)))
  have hn' : N ≤ n := Nat.cast_le.mp (le_of_add_le_add_right hn)
  have hd := hN n hn'
  rw [show (2:ℝ)*(1/2) = 1 by norm_num,one_mul,← log_lt_log_iff (mul_pos (exp_pos _) hp)
    (exp_pos _),log_mul (exp_pos _).ne' hp.ne',log_exp,log_exp] at hd
  have h₁ : 1 ≤ freq n := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hl : freq n * (-log (a n)) < freq n * (supportWeight a (freq n) + 1) := by
    rw [mul_add,supportWeight,mul_div_cancel₀ _ (freq_pos n).ne',mul_one]
    exact (mul_le_mul_of_nonneg_left (le_max_right 1 _) (freq_pos n).le).trans_lt
      (hc.trans_le (add_le_add (ha.mono hn) h₁))
  rw [mul_lt_mul_iff_of_pos_left (freq_pos n)] at hl
  linarith only [hl,hd]

theorem support_radius (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hb : unbounded T u) :
    radius (supportWeight (inputEnergy u₀ u₁)) u₀ u₁ = 1/2 ∧
      ¬ Data (supportWeight (inputEnergy u₀ u₁)) (1/2) u₀ u₁ := by
  let a := inputEnergy u₀ u₁
  have hs : UnboundedSupport a := input_support hu hT hb
  have hf := support_endpoint_failure hs
  have hn : ∀ᶠ n in atTop, 0 ≤ supportWeight a (freq n) :=
    Eventually.of_forall fun n => div_nonneg ((freq_pos n).le.trans (hs.le_cost _))
      (freq_pos n).le
  have hh (x : ℝ) (hx : 0 < x) (hx' : x < 1/2) :=
    Threshold.of_failure hx (support_data hu hT hx (by linarith only [hx'])) hf hn
  have ht := hh (1/4) (by norm_num) (by norm_num)
  refine ⟨le_antisymm ht.2.2.2 ?_,hf⟩
  by_contra! h
  obtain ⟨x,hx,hx'⟩ := exists_between h
  exact hx.not_ge (hh x ((ht.radius_pos (by norm_num)).trans hx) hx').2.2.1

/-- Every admitted monotone cost, including the envelope of a weight
with no monotonicity, is dominated by the one read from the data. -/
theorem Data.support_cost_le (hw : Data φ r u₀ u₁) (hr : 0 < r)
    (ha : UnboundedSupport (inputEnergy u₀ u₁))
    (hG : ∀ᶠ N in atTop, ∀ n, N ≤ freq n → G N ≤ freq n * φ (freq n)) :
    ∀ᶠ N in atTop, 2*r*G N ≤ supportCost (inputEnergy u₀ u₁) N := by
  let a := inputEnergy u₀ u₁
  change Summable (fun n => exp (2*r*φ (freq n)) * a n) at hw
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hw.tendsto_atTop_zero.eventually_lt_const zero_lt_one)
  filter_upwards [hG,eventually_ge_atTop (freq k)] with N hN hN'
  apply le_csInf (ha.nonempty N)
  rintro _ ⟨n,hn,hp,rfl⟩
  have hkn : k ≤ n := Nat.cast_le.mp (le_of_add_le_add_right (hN'.trans hn))
  have hh := hk n hkn
  rw [← log_lt_log_iff (mul_pos (exp_pos _) hp) zero_lt_one,
    log_mul (exp_pos _).ne' hp.ne',log_exp,log_one] at hh
  have h₀ : 2*r*φ (freq n) ≤ -log (a n) := by linarith only [hh]
  apply (mul_le_mul_of_nonneg_left (hN n hn) (by positivity : 0 ≤ 2*r)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h₀.trans (le_max_right ..)) (freq_pos n).le

/-- Conversely, any cost below the normalized one gives summability
at all strict subradii. No monotonicity is needed in this direction. -/
theorem data_of_support_bound (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hG : ∀ᶠ x in atTop, 2*r*G x ≤ supportCost (inputEnergy u₀ u₁) x)
    (hs : 0 < s) (hr : s < r) :
    Data (fun x => G x / x) s u₀ u₁ := by
  have hr' := hs.trans hr
  have hd : 0 < 2*r := by positivity
  have hw := support_data hu hT (div_pos hs hd)
    (by rw [← mul_div_assoc,div_lt_iff₀ hd]; linarith only [hr])
  have hf : Tendsto freq atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ => show (n : ℝ) ≤ freq n from
      le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  apply hw.of_eventually_le
  filter_upwards [hf.eventually hG] with n hn
  have hx := freq_pos n
  unfold supportWeight
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hn hx.le) (div_pos hs hd).le)
  exact le_of_eq (by field_simp)

#print axioms support_endpoint_failure
#print axioms support_radius
#print axioms Data.support_cost_le
#print axioms data_of_support_bound

end Kirchhoff.Sharp
