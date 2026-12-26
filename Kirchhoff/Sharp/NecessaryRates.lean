module

public import Kirchhoff.Sharp.NecessaryBarrier
public import Kirchhoff.Sharp.NecessaryConstants
public import Kirchhoff.Sharp.NecessaryCutoff
public import Kirchhoff.Sharp.NecessaryProfile

@[expose] public section

/-!
# Universal lower bounds for the logarithmically corrected powers

All statements here concern arbitrary physical solutions with an
unbounded higher norm. They use no property of a constructed cascade.
The integral estimate is eventual, while the pointwise estimate is
a frequent inequality.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {X : Flow} {T γ b r x₀ z : ℝ} {φ H G N : ℝ → ℝ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

/-- A sufficient test for a lower bound on the accumulated mass.
The independent comparison functions and inequalities involve only
the spectral weight, the radius and the conserved energy. -/
theorem spectral_barrier (h : X.Valid T) (hu : X.Unbounded T) (hw : ModalData X φ r)
    (hφ : ∀ C : ℝ, ∀ᶠ x in atTop, C * log x ≤ φ x)
    (hp : 0 < φ x₀) (hm : MonotoneOn φ (Ici x₀)) (hz : 0 < z) (hz' : z < 4*r)
    (hN : Tendsto N (𝓝[>] 0) atTop)
    (hc : ∀ C : ℝ, ∀ᶠ d in 𝓝[>] (0:ℝ), HasDerivAt H (-G d) d ∧
      H d ≤ z * N d * φ (N d) ∧ X.E * (N d)^2 + C ≤ G d) :
    ∀ᶠ y in 𝓝[>] (0:ℝ), H y ≤ X.F (T-y) := by
  have hf := cumulative_diverges h hu
  have hdiv : Tendsto (fun y => X.F (T-y)) (𝓝[>] (0:ℝ)) atTop :=
    tendsto_atTop.mpr fun w => Flow.remaining_eventually (T := T)
      (P := fun _ t => w ≤ X.F t) (tendsto_atTop.mp hf w)
  obtain ⟨C,a,ha,hs⟩ := sharp_cutoff h hu hw hφ hp hm hz hz'
  apply terminal_barrier (G := G) hdiv (mass_deriv h)
  refine ⟨a,ha,?_⟩
  filter_upwards [hN.eventually hs, hc C] with d hd hd'
  exact ⟨hd'.1, fun y hy hy' => (hd y hy (hy'.trans hd'.2.1)).trans hd'.2.2⟩

theorem necessary_integral (h : X.Valid T) (hγ : 0 < γ) (hγ' : γ < 1)
    (hr : 0 < r) (hw : ModalData X (weight γ b) r) (hb : X.Unbounded T) :
    ∀ c : ℝ, c < radiusThreshold X.E γ b r →
      ∀ᶠ y in 𝓝[>] (0:ℝ),
        c * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) y ≤ X.F (T-y) := by
  intro c hc
  obtain ⟨A,hA,z,hz,B,_,hz',hc',h₁,h₂⟩ :=
    choose_barrier (h.E_pos hb) hγ hγ' hr hc
  obtain ⟨x₀,hx,hm⟩ := weight_mono hγ b
  let k := (1+γ)/(1-γ)
  let q := 2*b/(1-γ)
  let H := fun d => B * profileTime k q d
  let G := fun d => B * (profileTime (k+1) q d * (k + q/log (1/d)))
  have hs := spectral_barrier (H := H) (G := G) h hb hw
    (weight_dominate hγ b) (weight_pos hx γ b) hm hz hz'
    ((rate_tendsto hγ' b).const_mul_atTop hA)
    (barrier_profile hγ hγ' hA h₁ h₂)
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1), hs] with y hy hscale
  exact (mul_le_mul_of_nonneg_right hc'.le (profileTime_pos k q hy.1 hy.2).le).trans hscale

/-- Universal lower bounds at every positive admitted radius. The first
gives a lower limit bound and the second an upper limit bound, allowing
either scaled quantity to have infinite limit superior. -/
theorem necessary_rates (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hγ : 0 < γ) (hγ' : γ < 1) (hr : 0 < r) (hw : Data (weight γ b) r u₀ u₁)
    (hb : unbounded T u) :
    let k := (1+γ)/(1-γ)
    let B := radiusThreshold (doubledEnergy u 0) γ b r
    0 < B ∧
    (∀ c : ℝ, c < B → ∀ᶠ h in 𝓝[>] (0:ℝ), c * profileTime k (2*b/(1-γ)) h ≤ I T u h) ∧
    (∀ c : ℝ, c < √(k*B) → ∃ᶠ h in 𝓝[>] (0:ℝ), c * rate γ b h < M u (T-h)) := by
  have h := valid hu hT
  have h₀ := sub_pos.mpr hγ'
  have hk : 0 < (1+γ)/(1-γ) := by positivity
  have hp := radiusThreshold_pos (b := b) (h.E_pos hb) hγ hγ' hr
  have hi := necessary_integral h hγ hγ' hr (hw.modal hu) hb
  have hm := mass_frequent h hk hp hi
  rw [rate_profile_eq hγ' b] at hm
  exact ⟨hp,hi,hm⟩

#print axioms spectral_barrier
#print axioms necessary_integral
#print axioms necessary_rates

end Kirchhoff.Sharp
