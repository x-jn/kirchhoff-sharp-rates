module

public import Kirchhoff.Sharp.NecessaryDefectCutoff
public import Kirchhoff.Sharp.NecessaryRates
public import Kirchhoff.Sharp.WeakTrace

@[expose] public section

/-!
# Power-logarithmic rates in terms of the terminal deficit

The constant is controlled by the doubled energy lost in the weak
trace. If no energy is lost, no fixed multiple of the predicted
critical rate can be an eventual upper bound.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {X : Flow} {T D γ b r : ℝ} {p q : ℕ → ℝ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

theorem DefectBudget.necessary_integral (hD : DefectBudget X T D)
    (hpos : 0 < D) (h : X.Valid T) (hγ : 0 < γ) (hγ' : γ < 1) (hr : 0 < r)
    (hw : ModalData X (weight γ b) r) (hb : X.Unbounded T) :
    ∀ c : ℝ, c < radiusThreshold D γ b r →
      ∀ᶠ y in 𝓝[>] (0:ℝ),
        c * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) y ≤ X.F (T-y) := by
  intro c hc
  obtain ⟨A,hA,z,hz,B,_,hz',hc',h₁,h₂⟩ := choose_barrier hpos hγ hγ' hr hc
  obtain ⟨x₀,hx,hm⟩ := weight_mono hγ b
  let k := (1+γ)/(1-γ)
  let q := 2*b/(1-γ)
  let H := fun d => B * profileTime k q d
  let G := fun d => B * (profileTime (k+1) q d * (k + q/log (1/d)))
  let N := fun d => A * rate γ b d
  have hN : Tendsto N (𝓝[>] 0) atTop := (rate_tendsto hγ' b).const_mul_atTop hA
  have hf := cumulative_diverges h hb
  have hdiv : Tendsto (fun y => X.F (T-y)) (𝓝[>] (0:ℝ)) atTop :=
    tendsto_atTop.mpr fun w => Flow.remaining_eventually (T := T)
      (P := fun _ t => w ≤ X.F t) (tendsto_atTop.mp hf w)
  obtain ⟨d,hd,hd'⟩ := exists_between (show z/2 < 2*r by linarith only [hz'])
  have ht := hw.spend hd' (weight_dominate hγ b)
  have hW : ∀ᶠ x in atTop, ∀ n, x ≤ freq n →
      x * weight γ b x ≤ freq n * weight γ b (freq n) := by
    filter_upwards [eventually_ge_atTop x₀] with x hx' n hn
    exact mul_le_mul hn (hm hx' (hx'.trans hn) hn)
      (weight_pos (hx.trans_le hx') γ b).le (freq_pos n).le
  obtain ⟨a,ha,hcut⟩ := hD.cutoff_tail (G := fun x => x * weight γ b x)
    h hb ht hW hz (by linarith only [hd])
  have hs : ∀ᶠ y in 𝓝[>] (0:ℝ), H y ≤ X.F (T-y) := by
    apply terminal_barrier (G := G) hdiv (mass_deriv h)
    refine ⟨a,ha,?_⟩
    filter_upwards [hN.eventually hcut,barrier_profile hγ hγ' hA h₁ h₂ 0] with x hcx hx'
    refine ⟨hx'.1, fun y hy hy' => ?_⟩
    have hl : H x ≤ z * (N x * weight γ b (N x)) := by
      rw [← mul_assoc]
      exact hx'.2.1
    exact (hcx y hy (hy'.trans hl)).trans (by simpa only [add_zero] using hx'.2.2)
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1), hs] with y hy hscale
  exact (mul_le_mul_of_nonneg_right hc'.le (profileTime_pos k q hy.1 hy.2).le).trans hscale

/-- Both lower bounds, with the physical energy replaced by an
arbitrary strict upper bound on its defect. -/
theorem DefectBudget.necessary_rates (hD : DefectBudget (Flow.physical T u) T D)
    (hpos : 0 < D) (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hγ : 0 < γ) (hγ' : γ < 1) (hr : 0 < r) (hw : Data (weight γ b) r u₀ u₁)
    (hb : unbounded T u) :
    let k := (1+γ)/(1-γ)
    let B := radiusThreshold D γ b r
    0 < B ∧
    (∀ c : ℝ, c < B → ∀ᶠ h in 𝓝[>] (0:ℝ), c * profileTime k (2*b/(1-γ)) h ≤ I T u h) ∧
    (∀ c : ℝ, c < √(k*B) → ∃ᶠ h in 𝓝[>] (0:ℝ), c * rate γ b h < M u (T-h)) := by
  have h := valid hu hT
  have h₀ := sub_pos.mpr hγ'
  have hk : 0 < (1+γ)/(1-γ) := by positivity
  have hp := radiusThreshold_pos (b := b) hpos hγ hγ' hr
  have hi := hD.necessary_integral hpos h hγ hγ' hr (hw.modal hu) hb
  have hm := mass_frequent h hk hp hi
  rw [rate_profile_eq hγ' b] at hm
  exact ⟨hp,hi,hm⟩

/-- The doubled energy missing at the terminal pair of coordinates. -/
def energyDefect (u : ℝ → ℝ → ℝ) (p q : ℕ → ℝ) : ℝ :=
  doubledEnergy u 0 - Escape.phaseEnergy 1 p q

theorem TracePair.defect_nonneg (h : TracePair T u p q) :
    0 ≤ energyDefect u p q :=
  sub_nonneg.mpr h.bound

theorem TracePair.budget (h : TracePair T u p q) (hu : SmoothSolution u T u₀ u₁)
    (hT : 0 < T) (hD : energyDefect u p q < D) :
    DefectBudget (Flow.physical T u) T D :=
  DefectBudget.of_trace hu hT h.coord h.psum h.qsum hD

#print axioms DefectBudget.necessary_integral
#print axioms DefectBudget.necessary_rates
#print axioms TracePair.budget

end Kirchhoff.Sharp
