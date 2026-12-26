module

public import Kirchhoff.Sharp.NecessaryDistortionTransfer

@[expose] public section

/-!
# Endpoint radii under a mean stiffness bound

No positive radius is assumed at either endpoint. A growth upper bound
ensures both sets of radii are bounded, so their real suprema have the
intended meaning even when the whole positive half-line is excluded.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {T γ b A C B L ω : ℝ} {φ : ℝ → ℝ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ f g : ℝ → ℝ}

private theorem dual_step (h₀ : 0 ∈ radii φ u₀ u₁) (h₁ : 0 ∈ radii φ f g)
    (hb : BddAbove (radii φ f g))
    (ht : ∀ r s, L < r-s → Data φ r u₀ u₁ → Data φ s f g) :
    BddAbove (radii φ u₀ u₁) ∧ radius φ u₀ u₁ ≤ radius φ f g + L := by
  have hh : radius φ f g + L ∈ upperBounds (radii φ u₀ u₁) := by
    intro r hr
    by_contra! hn
    obtain ⟨s,hs,hs'⟩ := exists_between
      (show radius φ f g < r-L by linarith only [hn])
    have hpos : 0 ≤ radius φ f g := le_csSup hb h₁
    have hd : Data φ s f g := ht r s (by linarith only [hs']) hr.2
    exact hs.not_ge (le_csSup hb ⟨hpos.trans hs.le,hd⟩)
  exact ⟨⟨_,hh⟩,csSup_le ⟨0,h₀⟩ hh⟩

theorem TracePair.radius_bound_of_dual_transfer
    (h : TracePair T u (fun n => freq n * coeff f n) (coeff g))
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hb : BddAbove (radii φ u₀ u₁))
    (ht : ∀ r s, L < r-s →
      (Data φ r u₀ u₁ → TerminalData φ s (fun n => freq n * coeff f n) (coeff g)) ∧
      (TerminalData φ r (fun n => freq n * coeff f n) (coeff g) → Data φ s u₀ u₁)) :
    BddAbove (radii φ f g) ∧ |radius φ u₀ u₁ - radius φ f g| ≤ L := by
  have hv := valid hu hT
  have h₀ : 0 ∈ radii φ u₀ u₁ := by
    refine ⟨le_rfl,(Data.iff_modal hu).mpr ?_⟩
    simpa only [ModalData,mul_zero,zero_mul,exp_zero,one_mul] using (hv.energy 0 hv.zero).summable
  have h₁ : 0 ∈ radii φ f g := by
    refine ⟨le_rfl,terminalData_iff.mp ?_⟩
    simpa only [TerminalData,mul_zero,zero_mul,exp_zero,one_mul,Pi.add_apply] using
      h.psum.add h.qsum
  obtain ⟨hb',hc⟩ := dual_step (L := L) h₁ h₀ hb
    (fun r s hs h' => (ht r s hs).2 (terminalData_iff.mpr h'))
  have hd := (dual_step (L := L) h₀ h₁ hb'
    (fun r s hs h' => terminalData_iff.mp ((ht r s hs).1 h'))).2
  refine ⟨hb',abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith only [hc,hd]

theorem TracePair.radius_transfer_mean
    (h : TracePair T u (fun n => freq n * coeff f n) (coeff g))
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (hb : unbounded T u)
    (hω : MeanStiffnessRate T u ω)
    (hγ : 0 < γ) (hγ' : γ < 1) (hA : 0 < A) (hC : 0 < C)
    (hi : ∀ᶠ y in 𝓝[>] (0:ℝ), I T u y ≤ C * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) y) :
    BddAbove (radii (weight γ b) u₀ u₁) ∧ BddAbove (radii (weight γ b) f g) ∧
      |radius (weight γ b) u₀ u₁ - radius (weight γ b) f g| ≤
        meanLoss ω γ b C A := by
  have hh := (h.radius_transfer hu hT hb hγ hγ' hA hC hi).1
  exact ⟨hh,h.radius_bound_of_dual_transfer hu hT hh (fun _ _ ht => h.transfer_mean hu hT hb hω hγ hγ' hA hC hi ht)⟩

theorem TracePair.radius_transfer_mean_of_mass
    (h : TracePair T u (fun n => freq n * coeff f n) (coeff g))
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (hb : unbounded T u)
    (hω : MeanStiffnessRate T u ω)
    (hγ : 0 < γ) (hγ' : γ < 1) (hA : 0 < A)
    (hm : ∀ᶠ y in 𝓝[>] (0:ℝ), M u (T-y) ≤ B * rate γ b y) :
    BddAbove (radii (weight γ b) u₀ u₁) ∧ BddAbove (radii (weight γ b) f g) ∧
      |radius (weight γ b) u₀ u₁ - radius (weight γ b) f g| ≤
        meanLoss ω γ b (B^2/((1+γ)/(1-γ))) A := by
  have hh := (h.radius_transfer_of_mass hu hT hb hγ hγ' hA hm).1
  exact ⟨hh,h.radius_bound_of_dual_transfer hu hT hh (fun _ _ ht => h.transfer_mean_of_mass hu hT hb hω hγ hγ' hA hm ht)⟩

#print axioms TracePair.radius_transfer_mean
#print axioms TracePair.radius_transfer_mean_of_mass

end Kirchhoff.Sharp
