module

public import Kirchhoff.Sharp.NecessaryTransfer
public import Kirchhoff.Sharp.NecessaryRadius
public import Kirchhoff.Sharp.Threshold

@[expose] public section

/-!
# Difference between the initial and terminal spectral radii

No positive radius is assumed at either endpoint. A growth upper bound
ensures both sets of radii are bounded, so their real suprema have the
intended meaning even when the whole positive half-line is excluded.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {T γ b A C B L : ℝ} {φ : ℝ → ℝ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ f g : ℝ → ℝ}

private theorem radius_step (h₀ : 0 ∈ radii φ u₀ u₁) (h₁ : 0 ∈ radii φ f g)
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

private theorem initial_finite (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hb : unbounded T u) (hγ : 0 < γ) (hγ' : γ < 1)
    (hi : ∀ᶠ y in 𝓝[>] (0:ℝ), I T u y ≤ C * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) y) :
    BddAbove (radii (weight γ b) u₀ u₁) := by
  have hn : ¬ ∀ r > 0, Data (weight γ b) r u₀ u₁ := by
    intro hall
    have hh := (every_radius_growth hu hT hγ hγ' hall hb).1 (C+1)
    obtain ⟨y,hy,h₁,h₂⟩ := ((eventually_mem_set.mpr
      (Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1))).and (hh.and hi)).exists
    exact (mul_lt_mul_of_pos_right (lt_add_one C)
      (profileTime_pos _ _ hy.1 hy.2)).not_ge (h₁.trans h₂)
  push Not at hn
  obtain ⟨r,_,hr⟩ := hn
  refine ⟨r, fun s hs => le_of_not_gt fun hgt => hr ?_⟩
  exact hs.2.of_le_radius hgt.le (Eventually.of_forall fun n => (weight_pos (freq_pos n) γ b).le)

private theorem radius_pair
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
  obtain ⟨hb',hc⟩ := radius_step (L := L) h₁ h₀ hb
    (fun r s hs h' => (ht r s hs).2 (terminalData_iff.mpr h'))
  have hd := (radius_step (L := L) h₀ h₁ hb'
    (fun r s hs h' => terminalData_iff.mp ((ht r s hs).1 h'))).2
  refine ⟨hb',abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith only [hc,hd]

theorem TracePair.radius_transfer
    (h : TracePair T u (fun n => freq n * coeff f n) (coeff g))
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (hb : unbounded T u)
    (hγ : 0 < γ) (hγ' : γ < 1) (hA : 0 < A) (hC : 0 < C)
    (hi : ∀ᶠ y in 𝓝[>] (0:ℝ), I T u y ≤ C * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) y) :
    BddAbove (radii (weight γ b) u₀ u₁) ∧ BddAbove (radii (weight γ b) f g) ∧
      |radius (weight γ b) u₀ u₁ - radius (weight γ b) f g| ≤
        transferLoss (Flow.physical T u).C γ b C A := by
  have hh := initial_finite hu hT hb hγ hγ' hi
  exact ⟨hh,radius_pair h hu hT hh (fun _ _ ht => h.transfer hu hT hb hγ hγ' hA hC hi ht)⟩

theorem TracePair.radius_transfer_of_mass
    (h : TracePair T u (fun n => freq n * coeff f n) (coeff g))
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (hb : unbounded T u)
    (hγ : 0 < γ) (hγ' : γ < 1) (hA : 0 < A)
    (hm : ∀ᶠ y in 𝓝[>] (0:ℝ), M u (T-y) ≤ B * rate γ b y) :
    BddAbove (radii (weight γ b) u₀ u₁) ∧ BddAbove (radii (weight γ b) f g) ∧
      |radius (weight γ b) u₀ u₁ - radius (weight γ b) f g| ≤
        transferLoss (Flow.physical T u).C γ b (B^2/((1+γ)/(1-γ))) A := by
  have h₀ := sub_pos.mpr hγ'
  have hk : 0 < (1+γ)/(1-γ) := by positivity
  have hm' := hm
  rw [← rate_profile_eq hγ' b] at hm'
  have hi := mass_integral_upper (valid hu hT) hk hm' (lt_add_one _)
  have hh := initial_finite hu hT hb hγ hγ' hi
  exact ⟨hh,radius_pair h hu hT hh (fun _ _ ht => h.transfer_of_mass hu hT hb hγ hγ' hA hm ht)⟩

#print axioms TracePair.radius_transfer
#print axioms TracePair.radius_transfer_of_mass

end Kirchhoff.Sharp
