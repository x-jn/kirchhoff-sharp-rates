module

public import Kirchhoff.Sharp.IntegralBasic
public import Kirchhoff.Gevrey.NecessaryIntegral

@[expose] public section

/-!
# Accumulated mass and frequent lower bounds for the same trajectory

The only input from the equation in these comparisons is that the
cumulative second moment has derivative equal to the squared mass.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Filter Set
open scoped Topology

variable {X : Necessary.Flow} {T p q B a τ γ b : ℝ}

/-- Differentiate the cumulative mass in remaining time. The right
derivative at the initial section suffices, since we only use interior times. -/
theorem mass_deriv (hv : X.Valid T) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), HasDerivAt (fun z => X.F (T-z)) (-(X.M2 (T-h))) h := by
  filter_upwards [Ioo_mem_nhdsGT hv.positive] with h hh
  have ht := sub_pos.mpr hh.2
  have hd := (hv.F_deriv ⟨ht.le, sub_lt_self T hh.1⟩).hasDerivAt (Ici_mem_nhds ht)
  apply (hd.comp h ((hasDerivAt_id' h).const_sub T)).congr_deriv
  ring

theorem mass_integral_upper (hv : X.Valid T) (hp : 0 < p)
    (hb : ∀ᶠ h in 𝓝[>] (0:ℝ), X.M (T-h) ≤ a * profileTime ((p+1)/2) (q/2) h)
    (hτ : a^2/p < τ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), X.F (T-h) ≤ τ * profileTime p q h := by
  apply profileTime_upper (D := fun h => X.M2 (T-h)) hp (mass_deriv hv) _ hτ
  filter_upwards [hb, Ioo_mem_nhdsGT hv.positive, Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)]
    with h hh ht hl
  have hm : 0 ≤ X.M (T-h) := Real.sqrt_nonneg _
  have hs := pow_le_pow_left₀ hm hh 2
  rwa [hv.sq ⟨(sub_pos.mpr ht.2).le, sub_lt_self T ht.1⟩, mul_pow,
    profileTime_sq p q hl.1 hl.2] at hs

theorem mass_integral_lower (hv : X.Valid T) (hp : 0 < p) (ha : 0 ≤ a)
    (hb : ∀ᶠ h in 𝓝[>] (0:ℝ), a * profileTime ((p+1)/2) (q/2) h ≤ X.M (T-h))
    (hτ : τ < a^2/p) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), τ * profileTime p q h ≤ X.F (T-h) := by
  apply profileTime_lower (D := fun h => X.M2 (T-h)) hp (mass_deriv hv) _ hτ
  filter_upwards [hb, Ioo_mem_nhdsGT hv.positive, Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)]
    with h hh ht hl
  have hs := pow_le_pow_left₀ (mul_nonneg ha (profileTime_pos _ _ hl.1 hl.2).le) hh 2
  rwa [hv.sq ⟨(sub_pos.mpr ht.2).le, sub_lt_self T ht.1⟩, mul_pow,
    profileTime_sq p q hl.1 hl.2] at hs

/-- A lower bound for the limit inferior of the accumulated mass implies a
lower bound for the limit superior of the mass. The two limits may be infinite. -/
theorem mass_frequent (hv : X.Valid T) (hp : 0 < p) (hB : 0 < B)
    (hi : ∀ c : ℝ, c < B → ∀ᶠ h in 𝓝[>] (0:ℝ), c * profileTime p q h ≤ X.F (T-h)) :
    ∀ c : ℝ, c < Real.sqrt (p*B) →
      ∃ᶠ h in 𝓝[>] (0:ℝ), c * profileTime ((p+1)/2) (q/2) h < X.M (T-h) := by
  intro c hc
  let d := max c 0
  have hd : d < Real.sqrt (p*B) := max_lt hc (Real.sqrt_pos.mpr (mul_pos hp hB))
  have hd' : d^2/p < B :=
    (div_lt_iff₀ hp).mpr (by rw [mul_comm]; exact (Real.lt_sqrt (le_max_right c 0)).mp hd)
  obtain ⟨u, hu, huB⟩ := exists_between hd'
  obtain ⟨v, huv, hvB⟩ := exists_between huB
  by_contra hf
  have hb : ∀ᶠ h in 𝓝[>] (0:ℝ), X.M (T-h) ≤ d * profileTime ((p+1)/2) (q/2) h := by
    filter_upwards [not_frequently.mp hf, Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)]
      with h hh ht
    exact (not_lt.mp hh).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (profileTime_pos _ _ ht.1 ht.2).le)
  obtain ⟨h, h1, h2, ht⟩ := ((hi v hvB).and ((mass_integral_upper hv hp hb hu).and
    (eventually_mem_set.mpr (Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1))))).exists
  exact (mul_lt_mul_of_pos_right huv (profileTime_pos p q ht.1 ht.2)).not_ge (h1.trans h2)

theorem mass_integral_profile (hv : X.Valid T) (hp : 0 < p)
    (hM : Comparable (𝓝[>] (0:ℝ)) (fun h => X.M (T-h)) (profileTime ((p+1)/2) (q/2))) :
    Comparable (𝓝[>] (0:ℝ)) (fun h => X.F (T-h)) (profileTime p q) := by
  obtain ⟨m, hm, M, hM, h⟩ := hM
  have hl : 0 < m^2/p := by positivity
  refine ⟨m^2/p/2, half_pos hl, M^2/p + 1, by positivity, ?_⟩
  exact (mass_integral_lower hv hp hm.le (h.mono fun _ ht => ht.1) (half_lt_self hl)).and
    (mass_integral_upper hv hp (h.mono fun _ ht => ht.2) (lt_add_of_pos_right _ one_pos))

/-- The logarithmic exponent in the integral is twice that in the mass,
including for a negative logarithmic correction. -/
theorem mass_primitive_remaining (hv : X.Valid T) (hγ : 0 < γ) (hγ' : γ < 1)
    (hM : Comparable (𝓝[>] (0:ℝ)) (fun h => X.M (T-h)) (rate γ b)) :
    Comparable (𝓝[>] (0:ℝ)) (fun h => X.F (T-h))
      (fun h => h ^ (-(1+γ)/(1-γ)) * (log (1/h)) ^ (2*b/(1-γ))) := by
  have h := sub_pos.mpr hγ'
  have he : profileTime (((1+γ)/(1-γ)+1)/2) ((2*b/(1-γ))/2) = rate γ b := by
    funext x
    rw [profileTime, rate, show -(((1+γ)/(1-γ)+1)/2) = -1/(1-γ) by field_simp; ring,
      show (2*b/(1-γ))/2 = b/(1-γ) by ring]
  rw [← he] at hM
  simp only [neg_div]
  exact mass_integral_profile hv (by positivity : 0 < (1+γ)/(1-γ)) hM

theorem mass_primitive (hv : X.Valid T) (hγ : 0 < γ) (hγ' : γ < 1)
    (hM : Comparable (𝓝[<] T) X.M (fun t => rate γ b (T-t))) :
    Comparable (𝓝[<] T) X.F
      (fun t => (T-t) ^ (-(1+γ)/(1-γ)) * (log (1/(T-t))) ^ (2*b/(1-γ))) := by
  have H : Tendsto (fun h => T-h) (𝓝[>] (0:ℝ)) (𝓝[<] T) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hi : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id'.mpr nhdsWithin_le_nhds
      simpa only [sub_zero] using hi.const_sub T
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact sub_lt_self T hh
  have Y : Tendsto (fun t => T-t) (𝓝[<] T) (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hi : Tendsto (fun t : ℝ => t) (𝓝[<] T) (𝓝 T) :=
        tendsto_id'.mpr nhdsWithin_le_nhds
      simpa only [sub_self] using hi.const_sub T
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.mpr ht
  have hm : Comparable (𝓝[>] (0:ℝ)) (fun h => X.M (T-h)) (rate γ b) := by
    simpa only [sub_sub_cancel] using hM.comp H
  simpa only [sub_sub_cancel] using (mass_primitive_remaining hv hγ hγ' hm).comp Y

#print axioms profileTime_deriv
#print axioms profileTime_upper
#print axioms profileTime_lower
#print axioms mass_frequent
#print axioms mass_primitive_remaining
#print axioms mass_primitive

end Kirchhoff.Sharp
