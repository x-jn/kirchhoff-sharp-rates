module

public import Kirchhoff.Sharp.NecessaryOscillation
public import Kirchhoff.Sharp.NecessaryOscillationProfile

@[expose] public section

/-!
# A lower bound for mean stiffness oscillation from the initial radius

One small enough time with a bounded normalized accumulated mass
forces an integrated departure from every reference stiffness, on a
common subinterval. Thus the best constant approximation may be chosen
afresh at each scale. The formula includes the exact terminal deficit.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {T γ b A B C D z r w : ℝ} {p q : ℕ → ℝ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

/-- One time and one mode suffice for every comparison stiffness. -/
theorem DefectBudget.mean_oscillation_mode (hD : DefectBudget (Flow.physical T u) T D)
    (hpos : 0 < D) (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (hb : unbounded T u)
    (hγ : 0 < γ) (hγ' : γ < 1) (hw : Data (weight γ b) r u₀ u₁)
    (hA : 0 < A) (hB : 0 < B) (hz : 0 < z) (hz' : z < 4*r)
    (h₁ : C + 2*w*A^2 < z * (1/(1-γ):ℝ)^b * A^(1+γ))
    (h₂ : C + 2*w*B^2 < z * (1/(1-γ):ℝ)^b * B^(1+γ))
    (h₃ : C + D*A^2 < z * (1/(1-γ):ℝ)^b * B^(1+γ)) :
    let X := Flow.physical T u
    ∀ᶠ y in 𝓝[>] (0:ℝ),
      I T u y ≤ C * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) y →
      ∃ s ∈ Ioo (T-y) T, D * (A * rate γ b y)^2 < X.M2 s ∧
        X.F s ≤ (C + D*A^2) * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) y ∧
        (∃ n, freq n ∈ Ico (A * rate γ b y) (B * rate γ b y) ∧ 0 < inputEnergy u₀ u₁ n) ∧
        ∀ L ∈ Icc 1 X.C, w*y < centerDeparture X L (T-y) s := by
  let X := Flow.physical T u
  have hl := band_cost hγ hγ' hA hB hz h₁ h₂
  have h₃' : C + D*A^2 + 0*B^2 < z * (1/(1-γ):ℝ)^b * B^(1+γ) := by simpa using h₃
  have hu' := band_cost hγ hγ' hB hB hz h₃' h₃'
  have hr := rate_tendsto hγ' b
  obtain ⟨N₀,_,hact⟩ := hD.activation hpos hu hT hb hw hz hz'
  obtain ⟨x₀,hx,hm⟩ := weight_mono hγ b
  filter_upwards [hact,hl,hu',Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1),
    (hr.const_mul_atTop hA).eventually (eventually_ge_atTop N₀),
    (hr.const_mul_atTop hB).eventually (eventually_ge_atTop x₀)]
    with y hact' hl' hu'' hy ha hb' hi
  obtain ⟨s,hs,hM,hF,n,hn,he,hc,hd⟩ := hact' _ ha
  have hmax : I T u y + D * (A * rate γ b y)^2 * y ≤
      (C + D*A^2) * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) y := by
    rw [profileTime_rate_sq hγ' b hy.1 hy.2] at hi ⊢
    linarith only [hi]
  have hbn : freq n < B * rate γ b y := by
    by_contra! hge
    have hu₁ := hu'' (B * rate γ b y) ⟨le_rfl,le_rfl⟩
    simp only [zero_mul,add_zero] at hu₁
    apply (hc.trans_le hmax).not_ge
    exact hu₁.trans (mul_le_mul (mul_le_mul_of_nonneg_left hge hz.le)
      (hm hb' (hb'.trans hge) hge) (weight_pos (hx.trans_le hb') γ b).le
      (mul_pos hz (freq_pos n)).le)
  refine ⟨s,hs,hM,hF.trans hmax,⟨n,⟨hn,hbn⟩,(inputEnergy_modal hu n).symm ▸ he⟩,?_⟩
  intro L hL
  by_contra! hsmall
  apply (hd L hL).not_ge
  apply le_trans _ (hl' (freq n) ⟨hn,hbn.le⟩)
  linarith only [hi,mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ 2 * freq n ^ 2)]

private theorem slack {d : ℝ} (hd : 0 ≤ d) (hr : 0 < r)
    (h₁ : C + 2*w*A^2 < 4*r * (1/(1-γ):ℝ)^b * A^(1+γ))
    (h₂ : C + 2*w*B^2 < 4*r * (1/(1-γ):ℝ)^b * B^(1+γ))
    (h₃ : C + d*A^2 < 4*r * (1/(1-γ):ℝ)^b * B^(1+γ)) :
    ∃ z > 0, z < 4*r ∧ ∃ D > d, 0 < D ∧
      C + 2*w*A^2 < z * (1/(1-γ):ℝ)^b * A^(1+γ) ∧
      C + 2*w*B^2 < z * (1/(1-γ):ℝ)^b * B^(1+γ) ∧
      C + D*A^2 < z * (1/(1-γ):ℝ)^b * B^(1+γ) := by
  let m := (1/(1-γ):ℝ)^b
  have hi : Tendsto (fun z => z) (𝓝[<] (4*r)) (𝓝 (4*r)) := tendsto_id'.mpr nhdsWithin_le_nhds
  have hs : ∀ᶠ z in 𝓝[<] (4*r), 0 < z ∧
      C + 2*w*A^2 < z * m * A^(1+γ) ∧ C + 2*w*B^2 < z * m * B^(1+γ) ∧
      C + d*A^2 < z * m * B^(1+γ) := by
    have ht (x : ℝ) : Tendsto (fun z => z * m * x^(1+γ)) (𝓝[<] (4*r))
        (𝓝 (4*r * m * x^(1+γ))) :=
      (hi.mul_const m).mul_const _
    exact (hi.eventually_const_lt (show 0 < 4*r by positivity)).and (((ht A).eventually_const_lt h₁).and
        (((ht B).eventually_const_lt h₂).and ((ht B).eventually_const_lt h₃)))
  obtain ⟨z,⟨hz,h₁',h₂',h₃'⟩,hz'⟩ := (hs.and (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  have hj : Tendsto (fun x => x) (𝓝[>] d) (𝓝 d) := tendsto_id'.mpr nhdsWithin_le_nhds
  have hlim : Tendsto (fun D => C + D*A^2) (𝓝[>] d) (𝓝 (C + d*A^2)) :=
    (hj.mul_const _).const_add C
  obtain ⟨D,hD,hD'⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and
    (hlim.eventually_lt_const h₃')).exists
  exact ⟨z,hz,hz',D,hD,hd.trans_lt hD,h₁',h₂',hD'⟩

/-- The deficit in the coefficient is the actual terminal energy loss. -/
theorem TracePair.mean_oscillation (h : TracePair T u p q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (hb : unbounded T u)
    (hγ : 0 < γ) (hγ' : γ < 1) (hr : 0 < r) (hw : Data (weight γ b) r u₀ u₁)
    (hA : 0 < A) (hB : 0 < B)
    (h₁ : C + 2*w*A^2 < 4*r * (1/(1-γ):ℝ)^b * A^(1+γ))
    (h₂ : C + 2*w*B^2 < 4*r * (1/(1-γ):ℝ)^b * B^(1+γ))
    (h₃ : C + energyDefect u p q*A^2 < 4*r * (1/(1-γ):ℝ)^b * B^(1+γ)) :
    let X := Flow.physical T u
    ∀ᶠ y in 𝓝[>] (0:ℝ),
      I T u y ≤ C * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) y →
      ∃ s ∈ Ioo (T-y) T, ∀ L ∈ Icc 1 X.C,
        w*y < centerDeparture X L (T-y) s := by
  obtain ⟨z,hz,hz',D,hD,hpos,h₁',h₂',h₃'⟩ := slack h.defect_nonneg hr h₁ h₂ h₃
  have he := (h.budget hu hT hD).mean_oscillation_mode hpos hu hT hb
    hγ hγ' hw hA hB hz hz' h₁' h₂' h₃'
  filter_upwards [he] with y hy hi
  obtain ⟨s,hs,_,_,_,hd⟩ := hy hi
  exact ⟨s,hs,hd⟩

#print axioms DefectBudget.mean_oscillation_mode
#print axioms TracePair.mean_oscillation

end Kirchhoff.Sharp
