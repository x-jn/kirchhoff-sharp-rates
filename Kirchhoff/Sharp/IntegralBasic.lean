module

public import Kirchhoff.Sharp.InverseBasic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-!
# Integration of power-logarithmic bounds

Write `h` for the time remaining. If a primitive has derivative
`-D h` in this variable, then bounding `D` at order `p+1` gives a
bound at order `p > 0` for the primitive. Every strict comparison
constant is retained, for either sign of the real logarithmic order.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Filter Set
open scoped Topology

/-- The comparison function is used only on the interval `0 < h < 1`. -/
def profileTime (p q h : ℝ) : ℝ := h ^ (-p) * (log (1/h)) ^ q

variable {p q h k τ : ℝ}

theorem profileTime_pos (p q : ℝ) (hh : 0 < h) (hh' : h < 1) :
    0 < profileTime p q h := by
  have hl := Real.log_pos ((one_lt_div hh).mpr hh')
  unfold profileTime
  positivity

theorem profileTime_tendsto (hp : 0 < p) (q : ℝ) :
    Tendsto (profileTime p q) (𝓝[>] (0:ℝ)) atTop :=
  profile_tendsto hp q

theorem profileTime_deriv (hh : 0 < h) (hh' : h < 1) :
    HasDerivAt (profileTime p q)
      (-(profileTime (p+1) q h * (p + q/log (1/h)))) h := by
  have hl := Real.log_pos ((one_lt_div hh).mpr hh')
  have hlog : HasDerivAt (fun x : ℝ => log (1 / x)) (-1 / h) h := by
    apply (((hasDerivAt_const h (1:ℝ)).fun_div (hasDerivAt_id' h) hh.ne').log
      (one_div_pos.mpr hh).ne').congr_deriv
    field_simp
    ring
  apply (((hasDerivAt_id' h).rpow_const (p := -p) (.inl hh.ne')).fun_mul
    (hlog.rpow_const (p := q) (.inl hl.ne'))).congr_deriv
  rw [profileTime, show -(p+1) = -p - 1 by ring,
    Real.rpow_sub_one hh.ne', Real.rpow_sub_one hl.ne']
  field_simp
  ring

theorem profileTime_sq (p q : ℝ) (hh : 0 < h) (hh' : h < 1) :
    profileTime ((p+1)/2) (q/2) h ^ 2 = profileTime (p+1) q h := by
  have hl := Real.log_pos ((one_lt_div hh).mpr hh')
  rw [profileTime, profileTime, mul_pow, ← Real.rpow_mul_natCast hh.le,
    ← Real.rpow_mul_natCast hl.le]
  push_cast
  ring_nf

theorem profileTime_factor (p q : ℝ) :
    Tendsto (fun h : ℝ => p + q/log (1/h)) (𝓝[>] 0) (𝓝 p) := by
  simpa only [add_zero] using (log_inv_tendsto.const_div_atTop q).const_add p

/-- A derivative nonnegative near zero bounds the primitive from above. -/
theorem primitive_bdd_near_zero {f : ℝ → ℝ}
    (hd : ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ y, HasDerivAt f y h ∧ 0 ≤ y) :
    ∃ C : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), f h ≤ C := by
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hd
  have hh (h : ℝ) (h' : h ∈ Ioo 0 u) : HasDerivAt f (deriv f h) h ∧ 0 ≤ deriv f h := by
    obtain ⟨v, hv, hv'⟩ := hsub h'
    rw [hv.deriv]
    exact ⟨hv, hv'⟩
  have hm : MonotoneOn f (Ioo 0 u) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo 0 u)
      (fun t ht => (hh t ht).1.continuousAt.continuousWithinAt) (f' := deriv f)
    · rw [isOpen_Ioo.interior_eq]
      exact fun t ht => (hh t ht).1.hasDerivWithinAt
    · rw [isOpen_Ioo.interior_eq]
      exact fun t ht => (hh t ht).2
  obtain ⟨t, ht, htu⟩ := exists_between (show (0:ℝ) < u from hu)
  refine ⟨f t, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT ht] with x hx
  exact hm ⟨hx.1, hx.2.trans htu⟩ ⟨ht, htu⟩ hx.2.le

variable {K D : ℝ → ℝ}

/-- A strict upper comparison absorbs the value of the primitive at any
fixed earlier time. No limit of the rescaled derivative is required. -/
theorem profileTime_upper (hp : 0 < p)
    (hd : ∀ᶠ h in 𝓝[>] (0:ℝ), HasDerivAt K (-(D h)) h)
    (hb : ∀ᶠ h in 𝓝[>] (0:ℝ), D h ≤ k * profileTime (p+1) q h)
    (hτ : k/p < τ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), K h ≤ τ * profileTime p q h := by
  obtain ⟨a, hka, ha⟩ := exists_between hτ
  have he := ((profileTime_factor p q).const_mul a).eventually_const_lt
    ((div_lt_iff₀ hp).mp hka)
  let f := fun h : ℝ => K h - a * profileTime p q h
  have hf : ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ y, HasDerivAt f y h ∧ 0 ≤ y := by
    filter_upwards [hd, hb, he, Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)]
      with h hd' hb' he' hh
    refine ⟨_, hd'.fun_sub ((profileTime_deriv (p := p) (q := q) hh.1 hh.2).const_mul a), ?_⟩
    have hm := mul_le_mul_of_nonneg_right he'.le (profileTime_pos (p+1) q hh.1 hh.2).le
    linarith only [hb', hm]
  obtain ⟨C, hC⟩ := primitive_bdd_near_zero hf
  have hs := (profileTime_tendsto hp q).eventually (eventually_ge_atTop (C/(τ-a)))
  filter_upwards [hC, hs] with h hc hs'
  unfold f at hc
  linarith only [hc, (div_le_iff₀ (sub_pos.mpr ha)).mp hs']

/-- The lower comparison follows by negating the primitive and its rate. -/
theorem profileTime_lower (hp : 0 < p)
    (hd : ∀ᶠ h in 𝓝[>] (0:ℝ), HasDerivAt K (-(D h)) h)
    (hb : ∀ᶠ h in 𝓝[>] (0:ℝ), k * profileTime (p+1) q h ≤ D h)
    (hτ : τ < k/p) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), τ * profileTime p q h ≤ K h := by
  have hd' : ∀ᶠ h in 𝓝[>] (0:ℝ), HasDerivAt (fun x => -(K x)) (-(-(D h))) h :=
    hd.mono fun _ ht => ht.fun_neg
  have hb' : ∀ᶠ h in 𝓝[>] (0:ℝ), -(D h) ≤ -k * profileTime (p+1) q h := by
    simpa only [neg_mul, neg_le_neg_iff] using hb
  have hτ' : -k/p < -τ := by rwa [neg_div, neg_lt_neg_iff]
  simpa only [neg_mul, neg_le_neg_iff] using
    profileTime_upper (D := fun h => -(D h)) hp hd' hb' hτ'

end Kirchhoff.Sharp
