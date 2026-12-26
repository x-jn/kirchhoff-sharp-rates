module

public import Kirchhoff.Numerals
public import Kirchhoff.Sharp.DilationMass
public import Kirchhoff.Sharp.DilationInverse
public import Kirchhoff.Sharp.Statement

@[expose] public section

/-!
# Sharp physical rates for weights controlled at one dilation

All positive moments and the accumulated mass refer to the same wave.
The low-frequency modification used to choose a schedule is removed
before stating the spectral and rate conclusions.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Set Filter Gevrey Necessary
open scoped Topology

variable {φ ψ : ℝ → ℝ} {a b D X T R : ℝ} {L : Shift} {d : ℕ → ℝ} {i : ℝ → ℕ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ f g : ℝ → ℝ}

section
attribute [local instance] Kirchhoff.numeralFour

def Dilation.Rates (φ : ℝ → ℝ) (T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ σ : ℝ, 0 < σ → Comparable (𝓝[<] T) (Z σ u)
    (fun t => Dilation.inverse φ (T-t) ^ (4*σ))) ∧
  Comparable (𝓝[<] T) (M u) (fun t => Dilation.inverse φ (T-t)) ∧
  Comparable (𝓝[>] (0:ℝ)) (I T u) (fun h => h * Dilation.inverse φ h ^ 2)

end

theorem Bands.dilation_rates (h : Bands a L.w T u d i) (ha : 1 < a) (hL : L.Good a)
    (hT : 0 < T) (hu : SmoothSolution u T u₀ u₁)
    (H : Dilation.Upper φ b D X) (hW : Window a L ψ) (he : ψ =ᶠ[atTop] φ)
    (hR : R < 1) (hs : ∀ j, L.w (j+1) ≤ L.w j * R) :
    Dilation.Rates φ T u := by
  have hf := h.frequency ha
  have hw : Comparable (𝓝[<] T) (fun t => φ (a^i t) / a^i t) (fun t => L.w (i t)) := by
    obtain ⟨c,hc,C,hC,hq⟩ := hW.samples ha
    refine ⟨c,hc,C,hC,?_⟩
    filter_upwards [hf.eventually he] with t ht
    rw [← ht]
    exact hq (i t)
  have hd := h.short_tail hT hR hs
  have hx := H.invert hf (hd.trans hw.symm)
  have hp := hx.symm.pos (hf.eventually (eventually_gt_atTop 0))
  refine ⟨fun σ hσ => (h.moment hT hσ).trans (hx.rpow hp (4*σ)),(h.mass ha hT).trans hx,?_⟩
  have hsquare : Comparable (𝓝[<] T) (fun t => (a^i t)^2)
      (fun t => Dilation.inverse φ (T-t) ^ 2) := by
    simpa only [Real.rpow_two] using hx.rpow hp 2
  have ht : ∀ᶠ t in 𝓝[<] T, 0 ≤ T-t :=
    (eventually_mem_set.mpr self_mem_nhdsWithin).mono fun _ ht => sub_nonneg.mpr (le_of_lt ht)
  have hi := (h.integrated ha hL hT hu).trans
    (hd.symm.mul hsquare ht (Eventually.of_forall fun _ => sq_nonneg _))
  have hsub : Tendsto (fun y => T-y) (𝓝[>] (0:ℝ)) (𝓝[<] T) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id'.mpr nhdsWithin_le_nhds
      simpa only [sub_zero] using hid.const_sub T
    · filter_upwards [self_mem_nhdsWithin] with y hy using sub_lt_self T hy
  simpa only [sub_sub_cancel] using hi.comp hsub

private theorem restore_weight (h : Outcome ψ T u₀ u₁ u f g) (he : ψ =ᶠ[atTop] φ) :
    Outcome φ T u₀ u₁ u f g := by
  refine ⟨h.breakdown,h.energy,h.smooth,h.boundary,h.domains,h.limits,h.defect,h.noStrong,
    h.ordinary,?_,h.radii,h.weighted⟩
  obtain ⟨r,R,hr,hr',h₀,ht,hf⟩ := h.thresholds
  have hlim : Tendsto freq atTop atTop := tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ))
    (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hfreq := hlim.eventually he
  exact ⟨r,R,hr,hr',(threshold_iff_of_eventuallyEq hfreq).mp h₀,
    fun t hh => (threshold_iff_of_eventuallyEq hfreq).mp (ht _ hh),
    (threshold_iff_of_eventuallyEq hfreq).mp hf⟩

/-- The weight may be arbitrary before the threshold X. -/
theorem Realization.dilation (H : Realization) {p : ℝ}
    (hb : 1 < b) (hp : 1 < p) (hD : D < b) (hX : 0 < X)
    (hφ : 0 < φ X) (hm : MonotoneOn φ (Ici X))
    (hr : ∀ x ≥ X, p * φ x ≤ φ (b*x) ∧ φ (b*x) ≤ D * φ x) :
    ∃ T u₀ u₁ u f g, Outcome φ T u₀ u₁ u f g ∧ Dilation.Rates φ T u := by
  obtain ⟨a,ha,_,hall⟩ := H
  have hpD := le_of_mul_le_mul_right ((hr X le_rfl).1.trans (hr X le_rfl).2) hφ
  have HU : Dilation.Upper φ b D X :=
    ⟨hb,(zero_lt_one.trans hp).trans_le hpD,hD,hX,hφ,hm,fun x hx => (hr x hx).2⟩
  let ψ (x : ℝ) := φ (max X x)
  have hψ (x) (_ : 0 < x) : 0 < ψ x :=
    hφ.trans_le (hm le_rfl (le_max_left _ _) (le_max_left _ _))
  have hmono : MonotoneOn ψ (Ioi 0) := fun _ _ _ _ h =>
    hm (le_max_left _ _) (le_max_left _ _) (max_le_max le_rfl h)
  have hs (x : ℝ) (hx : X ≤ x) : p * ψ x ≤ ψ (b*x) ∧ ψ (b*x) ≤ D * ψ x := by
    have hbx := hx.trans (le_mul_of_one_le_left (hX.trans_le hx).le hb.le)
    simpa only [ψ,max_eq_right hx,max_eq_right hbx] using hr x hx
  obtain ⟨L,hL,hW,R,hR,hstep⟩ := Dilation.schedule ha hb hp hD hX hψ hmono hs
  have he : ψ =ᶠ[atTop] φ :=
    (eventually_ge_atTop X).mono fun _ hx => congrArg φ (max_eq_right hx)
  obtain ⟨T,u₀,u₁,u,f,g,d,i,h,hbands⟩ := hall L hL ψ hW
  exact ⟨T,u₀,u₁,u,f,g,restore_weight h he,hbands.dilation_rates ha hL
    h.breakdown.positive h.breakdown.smooth HU hW he hR hstep⟩

#print axioms Bands.dilation_rates
#print axioms Realization.dilation

end Kirchhoff.Sharp
