module

public import Kirchhoff.Sharp.IntegralMoment
public import Kirchhoff.Sharp.IntegralCappedPeak

@[expose] public section

/-!
# Every fractional moment at a finite lower limit of the integral ratio

At the peaks selected under the extra ceiling, all frequencies with
nonnegligible contribution to the second moment above the small cutoff
are bounded by a fixed multiple of the target rate. This comparison
removes the restriction on the fractional order.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {X : Flow} {T γ b r B R α : ℝ} {Z : ℝ → ℝ}

private theorem large_multiplier (hγ : 0 < γ) (hγ' : γ < 1) (b R : ℝ) (hr : 0 < r) :
    ∃ L > 0, 2*R < r*L^2 * (L^(γ-1)*(1/(1-γ):ℝ)^b) := by
  have hP := one_div_pos.mpr (sub_pos.mpr hγ')
  have ht := (tendsto_rpow_atTop (add_pos hγ one_pos)).const_mul_atTop
    (mul_pos hr (Real.rpow_pos_of_pos hP b))
  obtain ⟨L,hL,hL'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (ht.eventually (eventually_gt_atTop (2*R)))).exists
  refine ⟨L,hL,hL'.trans_eq ?_⟩
  rw [show γ+1 = γ-1+2 by ring, Real.rpow_add hL, Real.rpow_two]
  ring

private theorem capped_middle_bound {ε h f x F L : ℝ} (hα : 0 ≤ α) (hr : 0 < r)
    (hB : 0 < B) (hε : 0 < ε) (hh : 0 < h) (hf : 0 < f) (hL : 0 < L)
    (hi : B*(h*f^2) ≤ F) (hl : ε*f ≤ x) (hu : x ≤ L*f) :
    x^2 ≤ 2*F / (r*(2*B*ε^α/(r*L^2)*h*f^α)) * x^α := by
  have hx := (mul_pos hε hf).trans_le hl
  have hF := (show 0 < B*(h*f^2) by positivity).trans_le hi
  calc
    _ ≤ (L*f)^2 := pow_le_pow_left₀ hx.le hu 2
    _ = 2*(B*(h*f^2)) / (r*(2*B*ε^α/(r*L^2)*h*f^α)) * (ε*f)^α := by
      rw [Real.mul_rpow hε.le hf.le]
      field_simp
    _ ≤ _ := mul_le_mul
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by norm_num)) (by positivity))
      (Real.rpow_le_rpow (by positivity) hl hα) (by positivity) (by positivity)

/-- One sequence with bounded integral ratio suffices for a lower
limit-superior bound on every positive fractional energy. -/
theorem moment_frequent_of_cap (hv : X.Valid T) (hE : 0 < X.E)
    (hγ : 0 < γ) (hγ' : γ < 1) (hr : 0 < r) (hw : TailData X (weight γ b) r)
    (hB : 0 < B) (hR : 0 < R)
    (hi : ∀ᶠ h in 𝓝[>] (0:ℝ),
      B * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) h ≤ X.F (T-h))
    (hu : ∃ᶠ h in 𝓝[>] (0:ℝ),
      X.F (T-h) < R * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) h)
    (hα : 0 ≤ α)
    (hZ : ∀ t ∈ Ico 0 T, HasSum (fun n => freq n ^ α * X.e n t) (Z t)) :
    ∃ C > 0, ∃ᶠ h in 𝓝[>] (0:ℝ), C * rate γ b h ^ α < Z (T-h) := by
  let k := (1+γ)/(1-γ)
  let q := 2*b/(1-γ)
  have hk : 0 < k := div_pos (by positivity) (sub_pos.mpr hγ')
  have hf := capped_peak hv hB (half_pos hk) (half_lt_self hk) hR hi hu
  have hlim : Tendsto (fun h => X.F (T-h)) (𝓝[>] (0:ℝ)) atTop :=
    tendsto_atTop_mono' _ hi ((profileTime_tendsto hk _).const_mul_atTop hB)
  refine moment_of_peak (K := fun h => X.F (T-h)) hv hE hγ hγ' hr hw hB (half_pos hk)
    hi ?_ hZ
  intro ε hε
  obtain ⟨L,hL,hL'⟩ := large_multiplier hγ hγ' b R hr
  obtain ⟨x₀,_,hm⟩ := weight_mono hγ b
  have hcut := (cutoff_ratio hγ hγ' b r hL).eventually_const_lt hL'
  let c := 2*B*ε^α/(r*L^2)
  have hc : 0 < c := by unfold c; positivity
  have he : ∀ᶠ h in 𝓝[>] (0:ℝ), X.F (T-h) < R * profileTime k q h →
      ∀ x : ℝ, ε * rate γ b h ≤ x → 0 < x → r * x * weight γ b x ≤ |X.b 0| + X.F (T-h) →
      x^2 ≤ 2*X.F (T-h) / (r*(c*h*rate γ b h^α)) * x^α := by
    filter_upwards [hi, hcut, Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1),
      hlim.eventually (eventually_ge_atTop |X.b 0|),
      (rate_tendsto hγ' b).eventually (eventually_gt_atTop 0),
      ((rate_tendsto hγ' b).const_mul_atTop hL).eventually (eventually_ge_atTop x₀)]
      with h hi' hs hh h₀ hpos hN hu' x hl hx hn
    rw [profileTime_rate_sq hγ' b hh.1 hh.2] at hi'
    apply capped_middle_bound hα hr hB hε hh.1 hpos hL hi' hl
    by_contra! hxl
    have hh' := (lt_div_iff₀ (profileTime_pos k q hh.1 hh.2)).mp hs
    have he' := mul_le_mul (mul_le_mul_of_nonneg_left hxl.le hr.le)
      (hm hN (hN.trans hxl.le) hxl.le) (weight_pos (mul_pos hL hpos) γ b).le (mul_pos hr hx).le
    linarith only [hh',he',hn,h₀,hu']
  exact ⟨c,hc,(hf.and_eventually he).mono (fun _ h => ⟨h.1.1, h.2 h.1.2⟩)⟩

#print axioms moment_frequent_of_cap

end Kirchhoff.Sharp
