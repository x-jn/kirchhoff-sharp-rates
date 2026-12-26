module

public import Kirchhoff.Sharp.WeakTraceLocalization
public import Kirchhoff.Sharp.WeakTraceWitness
public import Kirchhoff.Sharp.NecessaryMeanDistortion

@[expose] public section

/-!
# Terminal spectral data force mean stiffness excursions

The center may depend on the interval. At each late observation time
there is a single high mode that requires sufficient accumulated
departure from every constant reference stiffness. The lower estimate
holds simultaneously for all centers and every sufficiently late
upper endpoint of the integral.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary Escape
open scoped Topology

variable {T a b r γ R B ω : ℝ} {φ : ℝ → ℝ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ} {p q : ℕ → ℝ}

theorem TracePair.terminal_mean_witness (h : TracePair T u p q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (ha : 0 < a) (hm : a < escapedMass p q (doubledEnergy u 0))
    (hw : TerminalData φ r p q) (R : ℝ) :
    let X := Flow.physical T u
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∃ n, R ≤ freq n ∧ freq n < M u (T-d)/√a ∧
      ∀ᶠ s in 𝓝[<] T, s ∈ Ioo (T-d) T ∧ ∀ L ∈ Icc 1 X.C,
        2*r*(φ (freq n)/freq n) < centerDeparture X L (T-d) s := by
  intro X
  obtain ⟨c,hc,hc'⟩ := exists_between (sub_pos.mpr hm)
  have hm' : a+c < escapedMass p q (doubledEnergy u 0) := by linarith only [hc']
  filter_upwards [h.amplified_packet hu hT ha hc hm' hw R X.C, Ioo_mem_nhdsGT hT]
    with d hd hdT
  obtain ⟨F,hF,hcF⟩ := hd
  have hne : F.Nonempty := Finset.ne_empty_iff_nonempty.mp fun h₀ => by
    rw [h₀,Finset.sum_empty] at hcF
    exact hc.not_ge hcF
  obtain ⟨n,hn⟩ := hne
  obtain ⟨hn₁,hn₂,hn₃⟩ := hF n hn
  refine ⟨n,hn₁,hn₂,?_⟩
  have ht : T-d ∈ Ico 0 T := ⟨(sub_pos.mpr hdT.2).le,sub_lt_self _ hdT.1⟩
  have he : Tendsto (X.e n) (𝓝[<] T) (𝓝 (p n^2 + q n^2)) := by
    rw [add_comm]
    unfold X Flow.e Flow.physical
    simpa only [mul_pow] using ((h.coord n).2.pow 2).add ((h.coord n).1.pow 2)
  have hlim := ((he.const_mul X.C).const_mul (exp (2*r*φ (freq n)))).eventually_lt_const hn₃
  filter_upwards [hlim,Ioo_mem_nhdsLT ht.2] with s hs hsT
  refine ⟨hsT,?_⟩
  intro L hL
  by_contra! hsmall
  rw [← mul_div_assoc,le_div_iff₀' (freq_pos n)] at hsmall
  apply hs.not_ge
  refine (centered_integral_reverse (valid hu hT) hL.1 ht ⟨hsT.1.le,hsT.2⟩ n).trans ?_
  exact mul_le_mul (exp_le_exp.mpr hsmall)
    (mul_le_mul_of_nonneg_right hL.2 (X.e_nonneg n s))
    (mul_nonneg (zero_le_one.trans hL.1) (X.e_nonneg n s)) (exp_pos _).le

theorem TracePair.terminal_mean_clock (h : TracePair T u p q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (ha : 0 < a) (hm : a < escapedMass p q (doubledEnergy u 0))
    (hr : 0 < r) (hw : TerminalData φ r p q)
    (hW : AntitoneOn (fun x => φ x / x) (Ici R)) :
    let X := Flow.physical T u
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ᶠ s in 𝓝[<] T, s ∈ Ioo (T-d) T ∧ ∀ L ∈ Icc 1 X.C,
      2*r*(φ (M u (T-d)/√a) / (M u (T-d)/√a)) < centerDeparture X L (T-d) s := by
  intro X
  filter_upwards [h.terminal_mean_witness hu hT ha hm hw R] with d hd
  obtain ⟨n,hn,hn',hs⟩ := hd
  filter_upwards [hs] with s hs'
  have hratio := hW hn (hn.trans hn'.le) hn'.le
  exact ⟨hs'.1,fun L hL => (mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ 2*r)).trans_lt
    (hs'.2 L hL)⟩

/-- A norm estimate at a single late time enforces a lower bound on the
mean departure over the corresponding remaining interval. -/
theorem TracePair.terminal_mean_scale (h : TracePair T u p q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (hb : unbounded T u)
    (hγ : 0 < γ) (hγ' : γ < 1) (hr : 0 < r) (hw : TerminalData (weight γ b) r p q)
    (hB : 0 < B) (hω : ω < 2*r*(B/√(escapedMass p q (doubledEnergy u 0)))^(γ-1) *
      (1/(1-γ):ℝ)^b) :
    let X := Flow.physical T u
    ∀ᶠ d in 𝓝[>] (0:ℝ), M u (T-d) ≤ B * rate γ b d →
      ∀ᶠ s in 𝓝[<] T, s ∈ Ioo (T-d) T ∧ ∀ L ∈ Icc 1 X.C,
        ω*d < centerDeparture X L (T-d) s := by
  intro X
  let m := escapedMass p q (doubledEnergy u 0)
  have hg := h.defect_of_critical hu hT hb (hw.critical_power_log hγ hr)
  have hm : 0 < m := escapedMass_pos hg
  have hi : Tendsto (fun a : ℝ => a) (𝓝[<] m) (𝓝 m) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hD := (tendsto_const_nhds (x := B)).div hi.sqrt (sqrt_pos.mpr hm).ne'
  have hv := hD.rpow_const (p := γ-1) (Or.inl (by positivity))
  have ht := ((hv.const_mul (2*r)).mul_const ((1/(1-γ):ℝ)^b)).eventually_const_lt hω
  obtain ⟨a,ha,hsmall⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hm)).and ht).exists
  change ω < 2*r*(B/√a)^(γ-1)*(1/(1-γ):ℝ)^b at hsmall
  have hA := div_pos hB (sqrt_pos.mpr ha.1)
  have h₂ : 0 < 2*r := by positivity
  have hx : ω/(2*r) < (B/√a)^(γ-1) * (1/(1-γ):ℝ)^b :=
    (div_lt_iff₀ h₂).mpr (by linarith only [hsmall])
  have hk := (weight_ratio hγ hγ' b hA).eventually_const_lt hx
  obtain ⟨R,_,hW⟩ := weight_quotient_decreasing hγ' b
  filter_upwards [h.terminal_mean_witness hu hT ha.1 ha.2 hw R,hk,self_mem_nhdsWithin]
    with d hd hd' hd₀ hup
  obtain ⟨n,hn,hn',hs⟩ := hd
  have hle : freq n ≤ (B/√a) * rate γ b d := by
    rw [div_mul_eq_mul_div]
    exact hn'.le.trans (div_le_div_of_nonneg_right hup (sqrt_nonneg _))
  have hpos : 0 < d := hd₀
  have hb' := ((lt_div_iff₀ hpos).mp hd').trans_le (hW hn (hn.trans hle) hle)
  have hh := mul_lt_mul_of_pos_left hb' h₂
  rw [← mul_assoc,mul_div_cancel₀ _ h₂.ne'] at hh
  filter_upwards [hs] with s hs'
  exact ⟨hs'.1,fun L hL => hh.trans (hs'.2 L hL)⟩


private theorem frequent_larger_bound (hu : SmoothSolution u T u₀ u₁)
    (hT : 0 < T) (hγ : 0 < γ) (hγ' : γ < 1) (hB : 0 < B)
    (hupper : (∃ᶠ d in 𝓝[>] (0:ℝ), M u (T-d) ≤ B * rate γ b d) ∨
      (∃ᶠ d in 𝓝[>] (0:ℝ), I T u d ≤
        (B^2 / ((1+γ)/(1-γ))) * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) d))
    {D : ℝ} (hD : B < D) :
    ∃ᶠ d in 𝓝[>] (0:ℝ), M u (T-d) ≤ D * rate γ b d := by
  rcases hupper with hM | hI
  · exact (hM.and_eventually ((rate_tendsto hγ' b).eventually (eventually_gt_atTop 0))).mono
      fun _ hd => hd.1.trans (mul_le_mul_of_nonneg_right hD.le hd.2.le)
  let k := (1+γ)/(1-γ)
  let w := 2*b/(1-γ)
  have hp := sub_pos.mpr hγ'
  have hk : 0 < k := by unfold k; positivity
  have hlt : B^2/k < D^2/k := div_lt_div_of_pos_right
    (pow_lt_pow_left₀ hD hB.le (by decide : 2 ≠ 0)) hk
  obtain ⟨L,hL,hL'⟩ := exists_between hlt
  by_contra hf
  have he : profileTime ((k+1)/2) (w/2) = rate γ b := by
    funext x
    unfold k w
    rw [profileTime, rate, show -(((1+γ)/(1-γ)+1)/2) = -1/(1-γ) by field_simp; ring,
      show (2*b/(1-γ))/2 = b/(1-γ) by ring]
  have hm : ∀ᶠ d in 𝓝[>] (0:ℝ), D * profileTime ((k+1)/2) (w/2) d ≤ M u (T-d) := by
    rw [he]
    exact (not_frequently.mp hf).mono fun _ hh => (lt_of_not_ge hh).le
  have hl := mass_integral_lower (valid hu hT) hk (hB.trans hD).le hm hL'
  obtain ⟨d,hd,hd',hd₁⟩ := (hI.and_eventually
    (hl.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1))))).exists
  exact (mul_lt_mul_of_pos_right hL (profileTime_pos k w hd₁.1 hd₁.2)).not_ge (hd'.trans hd)

/-- The full terminal radius gives a frequent lower bound for the best
normalized mean departure. The test intervals may be obtained from
either kind of upper estimate. -/
theorem terminal_mean_oscillation {f g : ℝ → ℝ}
    (h : TracePair T u (fun n => freq n * coeff f n) (coeff g))
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (hb : unbounded T u)
    (hγ : 0 < γ) (hγ' : γ < 1) (hr : 0 < r) (hw : Data (weight γ b) r f g)
    (hB : 0 < B) (hupper :
      (∃ᶠ d in 𝓝[>] (0:ℝ), M u (T-d) ≤ B * rate γ b d) ∨
      (∃ᶠ d in 𝓝[>] (0:ℝ), I T u d ≤
        (B^2 / ((1+γ)/(1-γ))) * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) d)) :
    let X := Flow.physical T u
    let m := escapedMass (fun n => freq n * coeff f n) (coeff g) (doubledEnergy u 0)
    let ρ := radius (weight γ b) f g
    let K := 2*ρ*(B/√m)^(γ-1)*(1/(1-γ):ℝ)^b
    0 < K ∧ ∀ ν < K, ∃ᶠ d in 𝓝[>] (0:ℝ),
      ∀ᶠ s in 𝓝[<] T, s ∈ Ioo (T-d) T ∧ ∀ L ∈ Icc 1 X.C, ν*d < centerDeparture X L (T-d) s := by
  intro X m ρ K
  have ht := terminal_radius_of_upper h hu hT hb hγ hγ' hr hw hB hupper
  have hρ : 0 < ρ := hr.trans_le ht.2.1
  have hg := h.defect_of_critical hu hT hb ((terminalData_iff.mpr hw).critical_power_log hγ hr)
  have hm : 0 < m := escapedMass_pos hg
  have hp := sub_pos.mpr hγ'
  refine ⟨by unfold K; positivity,?_⟩
  intro ν hν
  let W := (1/(1-γ):ℝ)^b
  let V := 2*(B/√m)^(γ-1)*W
  have hV : 0 < V := by unfold V W; positivity
  have hx : max 0 (ν/V) < ρ := by
    refine max_lt hρ ((div_lt_iff₀ hV).mpr ?_)
    unfold V W
    unfold K at hν
    linarith only [hν]
  obtain ⟨r',hr',hx'⟩ := ht.1.exists_between hx
  have hr₀ := (le_max_left ..).trans_lt hx'.1
  have hv := (div_lt_iff₀ hV).mp ((le_max_right ..).trans_lt hx'.1)
  have hi : Tendsto (fun D : ℝ => D) (𝓝[>] B) (𝓝 B) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hj := (hi.div_const √m).rpow_const (p := γ-1) (Or.inl (by positivity))
  have hs : ν < 2*r'*(B/√m)^(γ-1)*W := by unfold V at hv; linarith only [hv]
  obtain ⟨D,hD,hxD⟩ := ((eventually_mem_set.mpr
    (self_mem_nhdsWithin : Ioi B ∈ 𝓝[>] B)).and
    (((hj.const_mul (2*r')).mul_const W).eventually_const_lt hs)).exists
  have hfm := frequent_larger_bound hu hT hγ hγ' hB hupper hD
  have he := h.terminal_mean_scale hu hT hb hγ hγ' hr₀ (terminalData_iff.mpr hr'.2)
    (hB.trans hD) hxD
  exact (hfm.and_eventually he).mono fun _ hd => hd.2 hd.1

/-- Any uniform mean distortion coefficient must exceed every strict
test coefficient that recurs on arbitrarily late intervals. -/
theorem MeanStiffnessRate.lower_of_frequent {K : ℝ} (h : MeanStiffnessRate T u ω)
    (hf : let X := Flow.physical T u
          ∀ ν < K, ∃ᶠ d in 𝓝[>] (0:ℝ),
            ∀ᶠ s in 𝓝[<] T, s ∈ Ioo (T-d) T ∧ ∀ L ∈ Icc 1 X.C,
              ν*d < centerDeparture X L (T-d) s) : K ≤ ω := by
  by_contra! hsmall
  obtain ⟨ν,hν,hν'⟩ := exists_between hsmall
  obtain ⟨d,hd,L,hL,hdep⟩ := ((hf ν hν').and_eventually (h.2 ν hν)).exists
  obtain ⟨s,hs,hlarge⟩ := hd.exists
  exact (hlarge L hL).not_ge (hdep s hs)

end Kirchhoff.Sharp

#print axioms Kirchhoff.Sharp.TracePair.terminal_mean_witness
#print axioms Kirchhoff.Sharp.TracePair.terminal_mean_clock
#print axioms Kirchhoff.Sharp.TracePair.terminal_mean_scale
#print axioms Kirchhoff.Sharp.terminal_mean_oscillation
#print axioms Kirchhoff.Sharp.MeanStiffnessRate.lower_of_frequent
