module

public import Kirchhoff.Sharp.Statement
public import Kirchhoff.Gevrey.ScaleTraceData

@[expose] public section

/-!
# Simultaneous transfer to physical observables

The weak convergence statement in the graph space is retained along
with its sine coordinates. The coordinate formulation of the absence
of a strong subsequence follows from the isometry in Jianuo Xu's
Kirchhoff Dirichlet formalization (CC BY 4.0).
-/

noncomputable section
namespace Kirchhoff.Sharp

open Set Filter Gevrey
open scoped Topology

variable {a T s γ b : ℝ} {φ : ℝ → ℝ} {L : Shift}
  {u₀ u₁ f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}

theorem Throughout.imp {P Q : (ℝ → ℝ) → (ℝ → ℝ) → Prop}
    (h : Throughout P T u₀ u₁ u f g) (hq : ∀ f g, P f g → Q f g) :
    Throughout Q T u₀ u₁ u f g :=
  ⟨hq _ _ h.1,fun t ht => hq _ _ (h.2.1 t ht),hq _ _ h.2.2⟩

theorem physical_outcome (h : Scale.WithTrace φ a L (1/2000) (1001/2000)) :
    ∃ T u₀ u₁ u f g d i, ∃ h : Outcome φ T u₀ u₁ u f g,
      Bands a L.w T u d i ∧
      FixedTerminal.Profile (1/2000) (1001/2000) T u f g h.breakdown.smooth.energy_domains := by
  obtain ⟨T,u₀,u₁,u,hs,f,g,hf,hSob,⟨d,i,hb⟩,⟨r,hr,h₀,h₁,h₂⟩,R,_,hR⟩ := h
  have hlt : r < R := lt_of_not_ge fun he => (hR r he).1 h₀
  refine ⟨T,u₀,u₁,u,f,g,d,i,⟨hs,?_,hf.smooth,hf.boundary,hf.domains,hf.limits,?_,?_,
    hSob,⟨r,R,hr,hlt,Threshold.of_bounds hr h₀ (fun t ht => (hR t ht).1),
      fun v hv => Threshold.of_bounds hr (h₁ v hv) (fun t ht => (hR t ht).2.1 v hv),
      Threshold.of_bounds hr h₂ (fun t ht => (hR t ht).2.2)⟩,
    fun _ ht => radii_eq_initial hs.smooth ht,
    fun _ ht _ hw => Scale.weighted_iff hs.smooth ht hw⟩,hb,hf⟩
  · intro t ht
    exact (hf.energy t ht).trans (by norm_num)
  · intro t ht
    exact le_trans (by norm_num) (hf.defect.2 t ht)
  · intro v hv a b hab h
    have ha : Summable (fun n => a n ^ 2) :=
      Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
        (fun _ => le_add_of_nonneg_right (sq_nonneg _)) hab
    have hb' : Summable (fun n => b n ^ 2) :=
      Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
        (fun _ => le_add_of_nonneg_left (sq_nonneg _)) hab
    let w : EnergySeq × EnergySeq :=
      (⟨a, mem_energySeq_iff.mpr ha⟩, ⟨b, mem_energySeq_iff.mpr hb'⟩)
    obtain ⟨z,hz⟩ := Dirichlet.coordinates.surjective w
    have hv' : Ico 0 T ∈ Filter.map v atTop := hv (Ico_mem_nhdsLT hs.positive)
    apply hf.noStrong v hv z
    apply tendsto_map'_iff.mp
    apply (Dirichlet.physicalPath_tendsto_iff hs.smooth.energy_domains hv' z).mpr
    rw [hz]
    exact tendsto_map'_iff.mpr h

theorem Outcome.orders (h : Outcome (weight γ b) T u₀ u₁ u f g) :
    Throughout (OrderThreshold γ b) T u₀ u₁ u f g := by
  obtain ⟨_,_,hr,_,hw⟩ := h.thresholds
  exact hw.imp fun _ _ hh => hh.orders hr

theorem Realization.power_log (H : Realization) : PowerLogFamily := by
  intro γ hγ hγ' b
  obtain ⟨a,ha,_,hall⟩ := H
  obtain ⟨L,hL,hW,R,hR,hs⟩ := schedule_exists hγ hγ' b a ha
  obtain ⟨T,u₀,u₁,u,f,g,d,i,h,hb⟩ := hall L hL _ hW
  exact ⟨T,u₀,u₁,u,f,g,h,h.orders,
    hb.power_rates ha h.breakdown.positive h.breakdown.smooth hγ hγ' hW hR hs⟩

theorem Rates.gevrey (h : Rates (1/s) 0 T u) (hs : 1 < s) : GevreyRates s T u := by
  have hp := zero_lt_one.trans hs
  have h₁ := sub_pos.mpr hs
  have h₂ := sub_pos.mpr ((div_lt_one hp).mpr hs)
  have hz (σ : ℝ) : -(4*σ)/(1-1/s) = -(4*σ*s)/(s-1) := by field_simp
  have hm : -1/(1-1/s) = -s/(s-1) := by field_simp
  have hi : -(1+1/s)/(1-1/s) = -(s+1)/(s-1) := by field_simp
  simpa only [Rates, GevreyRates, ratePow, rate, hz, hm, hi, mul_zero, zero_div,
    Real.rpow_zero, mul_one] using h

theorem PowerLogFamily.gevrey (H : PowerLogFamily) : GevreyFamily := by
  intro s hs
  have hp := zero_lt_one.trans hs
  obtain ⟨T,u₀,u₁,u,f,g,h,ho,hb⟩ :=
    H (1/s) (one_div_pos.mpr hp) ((div_lt_one hp).mpr hs) 0
  obtain ⟨r,_,hr,_,hd⟩ := h.thresholds
  refine ⟨T,u₀,u₁,u,f,g,?_,ho.imp (fun _ _ he => he.gevrey hp),
    ⟨r,hr,hd.imp fun _ _ he => data_gevrey_iff.mp he.1⟩,hb.gevrey hs⟩
  rw [show (fun x : ℝ => x ^ (1/s:ℝ)) = weight (1/s) 0 by
    funext x; simp only [weight, Real.rpow_zero, mul_one]]
  exact h

#print axioms physical_outcome
#print axioms Realization.power_log
#print axioms PowerLogFamily.gevrey

end Kirchhoff.Sharp
