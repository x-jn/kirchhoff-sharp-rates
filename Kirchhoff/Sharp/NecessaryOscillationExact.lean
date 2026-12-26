module

public import Kirchhoff.Sharp.NecessaryOscillationRates
public import Kirchhoff.Sharp.NecessaryDefectConverse
public import Kirchhoff.Sharp.WeakTraceVariation

@[expose] public section

/-!
# Initial spectral radius forces stiffness excursions

A critical bound on the accumulated mass along a sequence, together
with a positive initial radius, precludes a limiting stiffness. Each
admissible pair of comparison scales gives a quantitative lower bound
for the distortion. The radius used in the bound may be an excluded
endpoint of convergence.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {X : Flow} {T γ b A B C D z r w ω : ℝ} {p q : ℕ → ℝ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

theorem TracePair.critical_mean_oscillation (h : TracePair T u p q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (hb : unbounded T u)
    (hγ : 0 < γ) (hγ' : γ < 1) (hr : 0 < radius (weight γ b) u₀ u₁)
    (hA : 0 < A) (hB : 0 < B)
    (h₁ : C + 2*w*A^2 < 4*radius (weight γ b) u₀ u₁ * (1/(1-γ):ℝ)^b * A^(1+γ))
    (h₂ : C + 2*w*B^2 < 4*radius (weight γ b) u₀ u₁ * (1/(1-γ):ℝ)^b * B^(1+γ))
    (h₃ : C + energyDefect u p q*A^2 <
      4*radius (weight γ b) u₀ u₁ * (1/(1-γ):ℝ)^b * B^(1+γ)) :
    let X := Flow.physical T u
    ∀ᶠ y in 𝓝[>] (0:ℝ),
      I T u y ≤ C * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) y →
      ∃ s ∈ Ioo (T-y) T, ∀ L ∈ Icc 1 X.C,
        w*y < centerDeparture X L (T-y) s := by
  let R := radius (weight γ b) u₀ u₁
  have hi : Tendsto (fun x => x) (𝓝[<] R) (𝓝 R) := tendsto_id'.mpr nhdsWithin_le_nhds
  have ht (x : ℝ) :
      Tendsto (fun r => 4*r * (1/(1-γ):ℝ)^b * x^(1+γ))
        (𝓝[<] R) (𝓝 (4*R * (1/(1-γ):ℝ)^b * x^(1+γ))) :=
    ((hi.const_mul 4).mul_const _).mul_const _
  obtain ⟨r,hr₀,h₁',h₂',h₃'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hr)).and
    (((ht A).eventually_const_lt h₁).and (((ht B).eventually_const_lt h₂).and
      ((ht B).eventually_const_lt h₃)))).exists
  have hw := data_below_radius hr
    (Eventually.of_forall fun n => (weight_pos (freq_pos n) γ b).le) hr₀.2
  exact h.mean_oscillation hu hT hb hγ hγ' hr₀.1 hw hA hB h₁' h₂' h₃'

private theorem clamp_reference {c L V : ℝ} (hc : 1 ≤ c) (hV : c ≤ V) (hL : 1 ≤ L) :
    |c - min L V| / √(min L V) ≤ |c - L| / √L := by
  rcases le_total L V with h|h
  · rw [min_eq_left h]
  have hv := zero_lt_one.trans_le (hc.trans hV)
  have hl := zero_lt_one.trans_le hL
  rw [min_eq_right h,abs_of_nonpos (sub_nonpos.mpr hV),
    abs_of_nonpos (sub_nonpos.mpr (hV.trans h)),neg_sub,neg_sub,sub_div,sub_div]
  have he {x : ℝ} (hx : 0 < x) : x / √x = √x :=
    (div_eq_iff (sqrt_pos.mpr hx).ne').mpr (Real.mul_self_sqrt hx.le).symm
  rw [he hv,he hl]
  exact sub_le_sub (sqrt_le_sqrt h)
    (div_le_div_of_nonneg_left (zero_le_one.trans hc) (sqrt_pos.mpr hv) (sqrt_le_sqrt h))

theorem StiffnessRate.departure (hω : StiffnessRate T u ω) (hu : SmoothSolution u T u₀ u₁)
    (hT : 0 < T) (hw : ω < w) :
    let X := Flow.physical T u
    ∃ L ∈ Icc 1 X.C, ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ s ∈ Ioo (T-y) T,
      centerDeparture X L (T-y) s ≤ w*y := by
  let X := Flow.physical T u
  have h := valid hu hT
  obtain ⟨L,hL,hc⟩ := hω.2 w hw
  obtain ⟨a,ha,hc'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hc
  refine ⟨min L X.C,⟨le_min hL h.C_ge,min_le_right ..⟩,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ha),Ioo_mem_nhdsGT hT] with y hy hy' s hs
  have ht : T-y ∈ Ico 0 T := ⟨(sub_pos.mpr hy'.2).le,sub_lt_self _ hy'.1⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (show s-(T-y) ≤ y by linarith only [hs.2])
    (hω.1.trans hw.le))
  apply centerDeparture_le h ht ⟨hs.1.le,hs.2⟩
  intro t ht'
  have hv : t ∈ Ico 0 T := ⟨ht.1.trans ht'.1,ht'.2.trans_lt hs.2⟩
  have hl : t ∈ Ioo a T := ⟨by linarith only [hy.2,ht'.1],hv.2⟩
  exact (clamp_reference (h.lower t hv) (h.upper t hv) hL).trans
    ((div_le_iff₀ (sqrt_pos.mpr (zero_lt_one.trans_le hL))).mpr (hc' hl))

/-- Lower bound on every stiffness distortion rate, including the
one prescribed by the terminal energy defect. -/
theorem TracePair.input_distortion (h : TracePair T u p q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (hb : unbounded T u)
    (hγ : 0 < γ) (hγ' : γ < 1) (hr : 0 < radius (weight γ b) u₀ u₁)
    (hi : ∃ᶠ y in 𝓝[>] (0:ℝ), I T u y ≤ C * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) y)
    (hA : 0 < A) (hB : 0 < B)
    (h₃ : C + energyDefect u p q*A^2 <
      4*radius (weight γ b) u₀ u₁ * (1/(1-γ):ℝ)^b * B^(1+γ))
    (hω : StiffnessRate T u ω) :
    let m := 4*radius (weight γ b) u₀ u₁ * (1/(1-γ):ℝ)^b
    min ((m*A^(1+γ)-C)/(2*A^2)) ((m*B^(1+γ)-C)/(2*B^2)) ≤ ω := by
  intro m
  by_contra! hsmall
  obtain ⟨w,hw,hw'⟩ := exists_between hsmall
  have ha : C + 2*w*A^2 < m*A^(1+γ) := by
    have hlt := (lt_div_iff₀ (show 0 < 2*A^2 by positivity)).mp (lt_min_iff.mp hw').1
    linarith only [hlt]
  have hb' : C + 2*w*B^2 < m*B^(1+γ) := by
    have hlt := (lt_div_iff₀ (show 0 < 2*B^2 by positivity)).mp (lt_min_iff.mp hw').2
    linarith only [hlt]
  have hm := h.critical_mean_oscillation hu hT hb hγ hγ' hr hA hB ha hb' h₃
  obtain ⟨L,hL,hc⟩ := hω.departure hu hT hw
  obtain ⟨y,hy,hm',hc'⟩ := (hi.and_eventually (hm.and hc)).exists
  obtain ⟨s,hs,hlarge⟩ := hm' hy
  exact (hlarge L hL).not_ge (hc' s hs)

#print axioms TracePair.critical_mean_oscillation
#print axioms StiffnessRate.departure
#print axioms TracePair.input_distortion

end Kirchhoff.Sharp
