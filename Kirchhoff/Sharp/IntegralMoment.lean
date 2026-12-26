module

public import Kirchhoff.Sharp.IntegralPeak
public import Kirchhoff.Sharp.IntegralLogPeak
public import Kirchhoff.Sharp.IntegralMomentSplit

@[expose] public section

/-!
# A peak estimate for fractional moments of general smooth solutions

The ratio of the second moment to its time primitive determines the
observation times. The spectral cutoff estimate has its full strength
even if that primitive grows faster than the optimal integral profile.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

private theorem peak_fraction {E B d ε c h f α r A F M Z : ℝ}
    (hd : 0 < d) (hc : 0 < c) (hr : 0 < r) (hf : 0 < f)
    (hh : 0 < h) (hh' : h < 1) (hF : 0 < F) (hA : 0 ≤ A)
    (hε : E*ε^2 = d*B/4) (hi : B*(h*f^2) ≤ F) (ht : 4*A/d ≤ F) (hm : d*F < h*M)
    (hu : M ≤ E*(ε*f)^2 + 2*F / (r*(c*h*f^α)) * Z + A) :
    d*r*c/4 * f^α < Z := by
  have hl : h * (E*(ε*f)^2) ≤ d*F/4 := by
    calc
      _ = d * (B*(h*f^2)) / 4 := by rw [mul_pow, ← mul_assoc E, hε]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hi hd.le) (by norm_num)
  have ha : h*A ≤ d*F/4 := by
    linarith only [(div_le_iff₀' hd).mp ht, mul_le_of_le_one_left hA hh'.le]
  by_contra! hz
  have hz' : h * (2*F / (r*(c*h*f^α)) * Z) ≤ d*F/2 := by
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz
      (by positivity : 0 ≤ 2*F / (r*(c*h*f^α)))) hh.le).trans_eq
    field_simp
    norm_num
  linarith only [hl,ha,hz',hm,mul_le_mul_of_nonneg_left hu hh.le]

variable {X : Flow} {T γ b r B α : ℝ} {Z : ℝ → ℝ}

/-- The peak times need only accumulate at the endpoint. The comparison
quantity K can be the primitive itself or a larger quantity, provided it
still controls the frequencies above the small cutoff at those times. -/
theorem moment_of_peak {K : ℝ → ℝ} {d : ℝ} (hv : X.Valid T) (hE : 0 < X.E)
    (hγ : 0 < γ) (hγ' : γ < 1) (hr : 0 < r) (hw : TailData X (weight γ b) r)
    (hB : 0 < B) (hd : 0 < d)
    (hi : ∀ᶠ h in 𝓝[>] (0:ℝ),
      B * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) h ≤ K h)
    (hpeak : ∀ ε > 0, ∃ c > 0, ∃ᶠ h in 𝓝[>] (0:ℝ), d * K h < h * X.M2 (T-h) ∧
      ∀ x : ℝ, ε * rate γ b h ≤ x → 0 < x → r * x * weight γ b x ≤ |X.b 0| + X.F (T-h) →
        x^2 ≤ 2*K h / (r*(c*h*rate γ b h^α)) * x^α)
    (hZ : ∀ t ∈ Ico 0 T, HasSum (fun n => freq n ^ α * X.e n t) (Z t)) :
    ∃ C > 0, ∃ᶠ h in 𝓝[>] (0:ℝ), C * rate γ b h ^ α < Z (T-h) := by
  have hk : 0 < (1+γ)/(1-γ) := div_pos (by positivity) (sub_pos.mpr hγ')
  let ε := √(d*B/(4*X.E))
  have hε : 0 < ε := by unfold ε; positivity
  have he : X.E*ε^2 = d*B/4 := by
    rw [show ε = √(d*B/(4*X.E)) from rfl, Real.sq_sqrt (by positivity)]
    field_simp
  obtain ⟨A, hA, hsplit⟩ := moment_split hv hw
  obtain ⟨c, hc, hpk⟩ := hpeak ε hε
  have hlim : Tendsto K (𝓝[>] (0:ℝ)) atTop :=
    tendsto_atTop_mono' _ hi ((profileTime_tendsto hk _).const_mul_atTop hB)
  refine ⟨d*r*c/4, by positivity, ?_⟩
  refine (hpk.and_eventually ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hv.positive)).and
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1))).and
      ((hlim.eventually (eventually_gt_atTop 0)).and
        ((hlim.eventually (eventually_ge_atTop (4*A/d))).and
          (((rate_tendsto hγ' b).eventually (eventually_gt_atTop 0)).and hi)))))).mono ?_
  rintro h ⟨⟨hm, hm'⟩, ht, hh, hF, ht', hf, hi'⟩
  have hx : T-h ∈ Ico 0 T := ⟨(sub_pos.mpr ht.2).le, sub_lt_self _ ht.1⟩
  rw [profileTime_rate_sq hγ' b hh.1 hh.2] at hi'
  apply peak_fraction hd hc hr hf hh.1 hh.2 hF hA he hi' ht' hm
  have hh' := hh.1
  exact hsplit _ _ _ _ _ hx (by positivity) (hZ _ hx) hm'

private theorem log_window {x w I A : ℝ} (hr : 0 < r) (hx : 0 < x)
    (hw : 2/r ≤ w) (hA : A ≤ I) (hi : exp 1 ≤ I) (hi' : 2 ≤ I)
    (hn : r*x*w ≤ A+I) : log (exp 1+x) ≤ 2 * log I := by
  have hI := (exp_pos 1).trans_le hi
  have hx' : x ≤ I := by
    have hh := mul_le_mul_of_nonneg_left ((div_le_iff₀' hr).mp hw) hx.le
    linarith only [hn,hA,hh]
  have hh : exp 1 + x ≤ I^2 := by
    linarith only [hi,hx',mul_le_mul_of_nonneg_right hi' hI.le]
  apply (Real.log_le_log (by positivity) hh).trans_eq
  rw [Real.log_pow, Nat.cast_ofNat]

private theorem log_middle_bound {h c f x w A I : ℝ}
    (hc : 0 < c) (hh : 0 < h) (hL : 0 < log (1/h))
    (hf : 0 < f) (hx : 0 < x) (hr : 0 < r) (hI : 0 < I)
    (hA : A ≤ I) (hn : r*x*w ≤ A + I) (hl : log (exp 1+x) ≤ 2*log I)
    (hw : c*h*f^α * log (1/h) * x^2 ≤ x*w*x^α * log (exp 1+x)) :
    x^2 ≤ 2*logBudget I h / (r*(c/2*h*f^α)) * x^α := by
  rw [logBudget, div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < r*(c/2*h*f^α))]
  apply le_of_mul_le_mul_right _ (mul_pos (by norm_num : (0:ℝ) < 2) hL)
  rw [show 2*(I*(log I / log (1/h))) * x^α * (2*log (1/h)) = 2*I*x^α*(2*log I) by field_simp]
  have h₁ := mul_le_mul_of_nonneg_left hw hr.le
  have h₂ := mul_le_mul_of_nonneg_right (hn.trans (add_le_add_left hA _))
    (Real.rpow_pos_of_pos hx α).le
  have h₃ := mul_le_mul h₂ hl (log_shift_pos hx).le (by positivity)
  linarith only [h₁,h₃]

/-- No upper bound on the cumulative energy is assumed. The logarithmic
peak estimate pays for the extra logarithm in the spectral comparison. -/
theorem moment_frequent_of_integral (hv : X.Valid T) (hE : 0 < X.E)
    (hγ : 0 < γ) (hγ' : γ < 1) (hr : 0 < r) (hw : TailData X (weight γ b) r)
    (hB : 0 < B)
    (hi : ∀ᶠ h in 𝓝[>] (0:ℝ),
      B * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) h ≤ X.F (T-h))
    (hα : 1-γ < α ∨ (1-γ = α ∧ -1 ≤ b))
    (hZ : ∀ t ∈ Ico 0 T, HasSum (fun n => freq n ^ α * X.e n t) (Z t)) :
    ∃ C > 0, ∃ᶠ h in 𝓝[>] (0:ℝ), C * rate γ b h ^ α < Z (T-h) := by
  have hk : 0 < (1+γ)/(1-γ) := div_pos (by positivity) (sub_pos.mpr hγ')
  obtain ⟨hbudget, hmass⟩ := log_relative_mass_frequent hv hk hB hi
  refine moment_of_peak (K := fun h => logBudget (X.F (T-h)) h) hv hE hγ hγ' hr hw
    (mul_pos (half_pos hk) hB) (half_pos one_pos) hbudget ?_ hZ
  intro ε hε
  obtain ⟨c, hc, hfloor⟩ := weight_moment_floor hγ hγ' hε hα
  have hlim : Tendsto (fun h => X.F (T-h)) (𝓝[>] (0:ℝ)) atTop :=
    tendsto_atTop_mono' _ hi ((profileTime_tendsto hk _).const_mul_atTop hB)
  have hweight : ∀ᶠ x : ℝ in atTop, 2/r ≤ weight γ b x := by
    filter_upwards [weight_dominate hγ b (2/r), eventually_ge_atTop (exp 1)] with x hl hx
    exact (le_mul_of_one_le_right (by positivity) ((Real.le_log_iff_exp_le
      ((Real.exp_pos 1).trans_le hx)).mpr hx)).trans hl
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp hweight
  have he : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x : ℝ, ε * rate γ b h ≤ x → 0 < x →
      r * x * weight γ b x ≤ |X.b 0| + X.F (T-h) →
      x^2 ≤ 2*logBudget (X.F (T-h)) h / (r*(c/2*h*rate γ b h^α)) * x^α := by
    filter_upwards [self_mem_nhdsWithin, log_inv_tendsto.eventually (eventually_gt_atTop 0),
      (rate_tendsto hγ' b).eventually (eventually_gt_atTop 0),
      ((rate_tendsto hγ' b).const_mul_atTop hε).eventually (eventually_ge_atTop x₀),
      hlim.eventually (eventually_ge_atTop |X.b 0|), hlim.eventually (eventually_ge_atTop (exp 1)),
      hlim.eventually (eventually_ge_atTop 2), hfloor] with h hh hl hf hs h₀ h₁ h₂ hw' x hxn hx hn
    have hi' := (exp_pos 1).trans_le h₁
    have hx' := log_window hr hx (hx₀ x (hs.trans hxn)) h₀ h₁ h₂ hn
    exact log_middle_bound hc hh hl hf hx hr hi' h₀ hn hx' (hw' x hxn)
  exact ⟨c/2, half_pos hc, hmass.and_eventually he⟩

#print axioms moment_of_peak
#print axioms moment_frequent_of_integral

end Kirchhoff.Sharp
