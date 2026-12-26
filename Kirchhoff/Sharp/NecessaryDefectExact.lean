module

public import Kirchhoff.Sharp.NecessaryDefectRates
public import Kirchhoff.Sharp.ThresholdRadius

@[expose] public section

/-!
# Exact energy deficit and critical radius

The full-strength coefficient follows by approximation from above in
the defect and from below in the radius. Zero defect is treated by a
limit, never by division by zero.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {T D γ b r C : ℝ} {p q : ℕ → ℝ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

private theorem radiusThreshold_at_energy (hD : 0 < D) (hγ : 0 < γ) (hγ' : γ < 1)
    (b r : ℝ) :
    Tendsto (fun x => radiusThreshold x γ b r) (𝓝[>] D) (𝓝 (radiusThreshold D γ b r)) := by
  let k := (1+γ)/(1-γ)
  have h₀ := sub_pos.mpr hγ'
  have hk : 0 < k := by unfold k; positivity
  have ht : Tendsto (fun x : ℝ => x) (𝓝[>] D) (𝓝 D) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  exact (((tendsto_const_nhds (x := k)).div ht hD.ne').rpow_const
    (p := k) (Or.inr hk.le)).mul_const _

theorem radiusThreshold_at_zero (hγ : 0 < γ) (hγ' : γ < 1) (b : ℝ) (hr : 0 < r) :
    Tendsto (fun x => radiusThreshold x γ b r) (𝓝[>] (0:ℝ)) atTop := by
  let k := (1+γ)/(1-γ)
  have h₀ := sub_pos.mpr hγ'
  have hk : 0 < k := by unfold k; positivity
  have ht : Tendsto (fun x : ℝ => k/x) (𝓝[>] (0:ℝ)) atTop := by
    simpa only [div_eq_mul_inv] using
      ((tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop hk)
  exact ((tendsto_rpow_atTop hk).comp ht).atTop_mul_const
    (by positivity : 0 < (4*r*(1/(1-γ):ℝ)^b)^(k+1))

theorem TracePair.necessary_rates (h : TracePair T u p q)
    (hd : 0 < energyDefect u p q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hγ : 0 < γ) (hγ' : γ < 1) (hr : 0 < r) (hw : Data (weight γ b) r u₀ u₁)
    (hb : unbounded T u) :
    let k := (1+γ)/(1-γ)
    let B := radiusThreshold (energyDefect u p q) γ b r
    0 < B ∧
    (∀ c : ℝ, c < B → ∀ᶠ x in 𝓝[>] (0:ℝ), c * profileTime k (2*b/(1-γ)) x ≤ I T u x) ∧
    (∀ c : ℝ, c < √(k*B) → ∃ᶠ x in 𝓝[>] (0:ℝ), c * rate γ b x < M u (T-x)) := by
  have hk₀ := sub_pos.mpr hγ'
  have hk : 0 < (1+γ)/(1-γ) := by positivity
  have hp := radiusThreshold_pos (b := b) hd hγ hγ' hr
  have ht := radiusThreshold_at_energy hd hγ hγ' b r
  have hi : ∀ c : ℝ, c < radiusThreshold (energyDefect u p q) γ b r →
      ∀ᶠ x in 𝓝[>] (0:ℝ), c * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) x ≤ I T u x := by
    intro c hc
    obtain ⟨D,hD,hc'⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and
      (ht.eventually_const_lt hc)).exists
    have hB := h.budget hu hT hD
    exact (hB.necessary_rates (hd.trans hD) hu hT hγ hγ' hr hw hb).2.1 c hc'
  have hm := mass_frequent (valid hu hT) hk hp hi
  rw [rate_profile_eq hγ' b] at hm
  exact ⟨hp,hi,hm⟩

/-- The exact positive radius and the exact positive energy defect
enter simultaneously, even if the endpoint spectral series diverges. -/
theorem TracePair.critical_rates (h : TracePair T u p q)
    (hd : 0 < energyDefect u p q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hγ : 0 < γ) (hγ' : γ < 1) (hR : 0 < radius (weight γ b) u₀ u₁)
    (hb : unbounded T u) :
    let k := (1+γ)/(1-γ)
    let B := radiusThreshold (energyDefect u p q) γ b (radius (weight γ b) u₀ u₁)
    0 < B ∧
    (∀ c : ℝ, c < B → ∀ᶠ x in 𝓝[>] (0:ℝ), c * profileTime k (2*b/(1-γ)) x ≤ I T u x) ∧
    (∀ c : ℝ, c < √(k*B) → ∃ᶠ x in 𝓝[>] (0:ℝ), c * rate γ b x < M u (T-x)) := by
  let R := radius (weight γ b) u₀ u₁
  let D := energyDefect u p q
  let k := (1+γ)/(1-γ)
  let P := 1/(1-γ)
  have h₀ := sub_pos.mpr hγ'
  have hk : 0 < k := by unfold k; positivity
  have hp := radiusThreshold_pos (b := b) hd hγ hγ' hR
  have ht : Tendsto (fun x : ℝ => x) (𝓝[<] R) (𝓝 R) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hpt : Tendsto (radiusThreshold D γ b) (𝓝[<] R) (𝓝 (radiusThreshold D γ b R)) :=
    (((ht.const_mul 4).mul_const (P^b)).rpow_const
      (p := k+1) (Or.inr (by positivity))).const_mul ((k/D)^k)
  have hi : ∀ c : ℝ, c < radiusThreshold D γ b R → ∀ᶠ d in 𝓝[>] (0:ℝ),
      c * profileTime k (2*b/(1-γ)) d ≤ I T u d := by
    intro c hc
    obtain ⟨x,hx,hcx⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hR)).and
      (hpt.eventually_const_lt hc)).exists
    have hw := data_below_radius hR
      (Eventually.of_forall fun n => (weight_pos (freq_pos n) γ b).le) hx.2
    exact (h.necessary_rates hd hu hT hγ hγ' hx.1 hw hb).2.1 c hcx
  have hm := mass_frequent (valid hu hT) hk hp hi
  unfold k at hm
  rw [rate_profile_eq hγ' b] at hm
  exact ⟨hp,hi,hm⟩

/-- With full terminal energy, a single admitted positive radius
forces divergence of the scaled integral and unbounded scaled mass. -/
theorem TracePair.full_energy_growth (h : TracePair T u p q)
    (hd : energyDefect u p q = 0)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hγ : 0 < γ) (hγ' : γ < 1) (hr : 0 < r) (hw : Data (weight γ b) r u₀ u₁)
    (hb : unbounded T u) :
    (∀ c : ℝ, ∀ᶠ x in 𝓝[>] (0:ℝ),
      c * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) x ≤ I T u x) ∧
    (∀ c : ℝ, ∃ᶠ x in 𝓝[>] (0:ℝ), c * rate γ b x < M u (T-x)) := by
  have h₀ := sub_pos.mpr hγ'
  have hk : 0 < (1+γ)/(1-γ) := by positivity
  have hB := radiusThreshold_at_zero hγ hγ' b hr
  have hh (D : ℝ) (hD : 0 < D) := (h.budget hu hT (hd.trans_lt hD)).necessary_rates
    hD hu hT hγ hγ' hr hw hb
  constructor
  · intro c
    obtain ⟨D,hD,hc⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and
      (hB.eventually (eventually_gt_atTop c))).exists
    exact (hh D hD).2.1 c hc
  · intro c
    have hM := Real.tendsto_sqrt_atTop.comp (hB.const_mul_atTop hk)
    obtain ⟨D,hD,hc⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and
      (hM.eventually (eventually_gt_atTop c))).exists
    exact (hh D hD).2.2 c hc

#print axioms radiusThreshold_at_zero
#print axioms TracePair.necessary_rates
#print axioms TracePair.critical_rates
#print axioms TracePair.full_energy_growth

end Kirchhoff.Sharp
