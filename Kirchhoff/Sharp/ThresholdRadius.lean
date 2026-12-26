module

public import Kirchhoff.Sharp.Threshold
public import Kirchhoff.Sharp.NecessaryRadius

@[expose] public section

/-!
# Necessary constants at the critical radius

Positive real supremum is exactly the finite, positive radius case.
Approaching this supremum through strictly smaller radii preserves all
strict tests in the lower estimates, including at an excluded endpoint.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {φ f g : ℝ → ℝ} {t : ℝ}

theorem radius_pos_iff :
    0 < radius φ f g ↔ (∃ r : ℝ, 0 < r ∧ Data φ r f g) ∧ BddAbove (radii φ f g) := by
  constructor
  · intro h
    have hn : (radii φ f g).Nonempty := by
      by_contra hn
      rw [radius, Set.not_nonempty_iff_eq_empty.mp hn, Real.sSup_empty] at h
      exact lt_irrefl _ h
    have hb : BddAbove (radii φ f g) := by
      by_contra hb
      rw [radius, Real.sSup_of_not_bddAbove hb] at h
      exact lt_irrefl _ h
    obtain ⟨r,hr,hlt,_⟩ := (isLUB_csSup hn hb).exists_between h
    exact ⟨⟨r,hlt,hr.2⟩,hb⟩
  · rintro ⟨⟨r,hr,hd⟩,hb⟩
    exact hr.trans_le (le_csSup hb (show r ∈ radii φ f g from ⟨hr.le,hd⟩))

theorem data_below_radius (hr : 0 < radius φ f g)
    (hφ : ∀ᶠ n : ℕ in atTop, 0 ≤ φ (freq n)) (ht : t < radius φ f g) : Data φ t f g := by
  obtain ⟨⟨r,hr',hd⟩,hb⟩ := radius_pos_iff.mp hr
  have hn : (radii φ f g).Nonempty := ⟨r,hr'.le,hd⟩
  obtain ⟨x,hx,hlt,_⟩ := (isLUB_csSup hn hb).exists_between ht
  exact hx.2.of_le_radius hlt.le hφ

variable {T γ b C : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

/-- The constants depend on the exact finite positive radius, regardless
of convergence or divergence of the series at that radius. -/
theorem necessary_exact_radius (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hγ : 0 < γ) (hγ' : γ < 1) (hR : 0 < radius (weight γ b) u₀ u₁)
    (hb : unbounded T u) :
    let k := (1+γ)/(1-γ)
    let B := radiusThreshold (doubledEnergy u 0) γ b (radius (weight γ b) u₀ u₁)
    0 < B ∧
    (∀ c : ℝ, c < B → ∀ᶠ h in 𝓝[>] (0:ℝ), c * profileTime k (2*b/(1-γ)) h ≤ I T u h) ∧
    (∀ c : ℝ, c < √(k*B) → ∃ᶠ h in 𝓝[>] (0:ℝ), c * rate γ b h < M u (T-h)) := by
  let R := radius (weight γ b) u₀ u₁
  let E := doubledEnergy u 0
  let k := (1+γ)/(1-γ)
  let P := 1/(1-γ)
  have h := valid hu hT
  have h₀ := sub_pos.mpr hγ'
  have hk : 0 < k := by unfold k; positivity
  have hp := radiusThreshold_pos (b := b) (h.E_pos hb) hγ hγ' hR
  have ht : Tendsto (fun x : ℝ => x) (𝓝[<] R) (𝓝 R) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hpt : Tendsto (radiusThreshold E γ b) (𝓝[<] R) (𝓝 (radiusThreshold E γ b R)) :=
    (((ht.const_mul 4).mul_const (P^b)).rpow_const
      (p := k+1) (Or.inr (by positivity))).const_mul ((k/E)^k)
  have hi : ∀ c : ℝ, c < radiusThreshold E γ b R → ∀ᶠ d in 𝓝[>] (0:ℝ),
      c * profileTime k (2*b/(1-γ)) d ≤ I T u d := by
    intro c hc
    obtain ⟨x,hx,hcx⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hR)).and
      (hpt.eventually_const_lt hc)).exists
    have hw := data_below_radius hR
      (Eventually.of_forall fun n => (weight_pos (freq_pos n) γ b).le) hx.2
    exact (necessary_rates hu hT hγ hγ' hx.1 hw hb).2.1 c hcx
  have hm := mass_frequent h hk hp hi
  unfold k at hm
  rw [rate_profile_eq hγ' b] at hm
  exact ⟨hp,hi,hm⟩

/-- An eventual mass bound therefore constrains the exact radius. -/
theorem rate_bounds_exact_radius (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hγ : 0 < γ) (hγ' : γ < 1) (hR : 0 < radius (weight γ b) u₀ u₁)
    (hb : unbounded T u)
    (hc : ∀ᶠ h in 𝓝[>] (0:ℝ), M u (T-h) ≤ C * rate γ b h) :
    √((1+γ)/(1-γ)*radiusThreshold (doubledEnergy u 0) γ b
      (radius (weight γ b) u₀ u₁)) ≤ C := by
  by_contra! hlt
  have hf := (necessary_exact_radius hu hT hγ hγ' hR hb).2.2 C hlt
  exact hf (hc.mono fun _ hx => hx.not_gt)

/-- The universal route to finiteness needs no information on the
location or size of any individual Fourier packet. -/
theorem threshold_of_rate_upper {r : ℝ} (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hγ : 0 < γ) (hγ' : γ < 1) (hr : 0 < r) (hw : Data (weight γ b) r u₀ u₁)
    (hb : unbounded T u)
    (hc : ∀ᶠ h in 𝓝[>] (0:ℝ), M u (T-h) ≤ C * rate γ b h) :
    ∃ R : ℝ, Threshold (weight γ b) r R u₀ u₁ ∧
      √((1+γ)/(1-γ)*radiusThreshold (doubledEnergy u 0) γ b
        (radius (weight γ b) u₀ u₁)) ≤ C := by
  have hp : ¬ ∀ x > 0, Data (weight γ b) x u₀ u₁ := by
    intro hall
    exact (every_radius_growth hu hT hγ hγ' hall hb).2 C (hc.mono fun _ hx => hx.not_gt)
  push Not at hp
  obtain ⟨R,_,hn⟩ := hp
  have h := Threshold.of_failure hr hw hn
    (Eventually.of_forall fun n => (weight_pos (freq_pos n) γ b).le)
  exact ⟨R,h,rate_bounds_exact_radius hu hT hγ hγ' (h.radius_pos hr) hb hc⟩

#print axioms threshold_of_rate_upper
#print axioms radius_pos_iff
#print axioms data_below_radius
#print axioms necessary_exact_radius
#print axioms rate_bounds_exact_radius

end Kirchhoff.Sharp
