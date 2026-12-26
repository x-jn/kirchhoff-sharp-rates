module

public import Kirchhoff.Numerals
public import Kirchhoff.Sharp.AsymptoticInverse
public import Kirchhoff.Sharp.AsymptoticCost
public import Kirchhoff.Sharp.NecessaryClipped

@[expose] public section

/-!
# A necessary clock at the generalized inverse

At every sufficiently late time a single generalized inverse controls
both the instantaneous norm and the integrated cost. The coefficient
of the squared cutoff is independent of the size of a possible jump.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter MeasureTheory Necessary
open scoped Topology

variable {x₀ T r z K D : ℝ} {G φ : ℝ → ℝ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

section
attribute [local instance] Kirchhoff.numeralTwo

def InverseClock (G : ℝ → ℝ) (x₀ z D T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  let N := fun h => costInverse G x₀ (I T u h/z)
  Tendsto N (𝓝[>] (0:ℝ)) atTop ∧
  ∃ B ≥ 0, ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < N h ∧
    M u (T-h)^2 ≤ D * (N h)^2 + B ∧
    IntegrableOn (fun v => G v / v^3) (Ioi (N h)) ∧
    2*z * (∫ v in Ioi (N h), G v / v^3) - I T u h/(N h)^2 ≤ D*h

end

theorem inverse_clock_bounds {B : ℝ} (hv : (Flow.physical T u).Valid T) (hb : unbounded T u)
    (hg : Tendsto G atTop atTop) (hm : MonotoneOn G (Ici x₀)) (hz : 0 < z)
    (hcut : ∃ a > 0, ∀ᶠ N in atTop, ∀ y ∈ Ioo 0 a,
      I T u y ≤ z * G N → massSq u (T-y) ≤ D * N^2 + B)
    (hi : ∀ᶠ N in atTop, IntegrableOn (fun v => G v / v^3) (Ioi N))
    (hclock : ∀ᶠ y in 𝓝[>] (0:ℝ),
      2 * (∫ v in Ioi x₀, max (z*G v - I T u y) 0 / v^3) ≤ D*y) :
    let N := fun h => costInverse G x₀ (I T u h/z)
    Tendsto N (𝓝[>] (0:ℝ)) atTop ∧
    ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < N h ∧
      M u (T-h)^2 ≤ D * (N h)^2 + B ∧
      IntegrableOn (fun v => G v / v^3) (Ioi (N h)) ∧
      2*z * (∫ v in Ioi (N h), G v / v^3) - I T u h/(N h)^2 ≤ D*h := by
  let X := Flow.physical T u
  have hI : Tendsto (I T u) (𝓝[>] (0:ℝ)) atTop :=
    tendsto_atTop.mpr fun w => Flow.remaining_eventually (T := T)
      (P := fun _ t => w ≤ X.F t) (tendsto_atTop.mp (cumulative_diverges hv hb) w)
  let N := fun h => costInverse G x₀ (I T u h/z)
  have ht : Tendsto N (𝓝[>] (0:ℝ)) atTop :=
    (costInverse_tendsto hg hm).comp (hI.atTop_div_const hz)
  obtain ⟨a,ha,hcut'⟩ := hcut
  obtain ⟨L,hL⟩ := eventually_atTop.mp hcut'
  refine ⟨ht,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hv.positive, Ioo_mem_nhdsGT ha, hclock, ht.eventually hi,
    ht.eventually (eventually_ge_atTop L), ht.eventually (eventually_gt_atTop 0)]
    with h h₁ h₂ h₃ hi' hL' hn
  have ht' : T-h ∈ Ico 0 T := ⟨(sub_pos.mpr h₁.2).le, sub_lt_self _ h₁.1⟩
  refine ⟨hn,?_,hi',?_⟩
  · have hs : M u (T-h)^2 = massSq u (T-h) := hv.sq ht'
    rw [hs]
    have hf : Tendsto (fun x => D * x^2 + B) (𝓝[>] (N h)) (𝓝 (D * (N h)^2 + B)) :=
      (((tendsto_id'.mpr nhdsWithin_le_nhds).pow 2).const_mul D).add_const B
    apply ge_of_tendsto hf
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact hL x (hL'.trans hx.le) h h₂ ((div_le_iff₀' hz).mp (le_of_costInverse_lt hg hm hx))
  · exact (costInverse_integral hg hm hz hn hi').2.symm.le.trans h₃

theorem inverse_clock_of_estimates (hv : (Flow.physical T u).Valid T) (hb : unbounded T u)
    (hg : Tendsto G atTop atTop) (hm : MonotoneOn G (Ici x₀)) (hz : 0 < z)
    (hcut : ∃ B : ℝ, ∃ a > 0, ∀ᶠ N in atTop, ∀ y ∈ Ioo 0 a,
      I T u y ≤ z * G N → massSq u (T-y) ≤ D * N^2 + B)
    (hi : ∀ᶠ N in atTop, IntegrableOn (fun v => G v / v^3) (Ioi N))
    (hclock : ∀ᶠ y in 𝓝[>] (0:ℝ),
      2 * (∫ v in Ioi x₀, max (z*G v - I T u y) 0 / v^3) ≤ D*y) :
    InverseClock G x₀ z D T u := by
  obtain ⟨B,hB⟩ := hcut
  obtain ⟨ht,hh⟩ := inverse_clock_bounds hv hb hg hm hz hB hi hclock
  refine ⟨ht,max B 0,le_max_right ..,?_⟩
  filter_upwards [hh] with h hh'
  exact ⟨hh'.1,hh'.2.1.trans (add_le_add_right (le_max_left B 0) _),hh'.2.2⟩

/-- The universal simultaneous clock and mass estimate, for every
strict fraction of four times the initial spectral radius. -/
theorem generalized_clock (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hw : Data φ r u₀ u₁) (hb : unbounded T u)
    (hg : Tendsto G atTop atTop) (hm : MonotoneOn G (Ici x₀))
    (hG : ∀ᶠ N in atTop, ∀ n, N ≤ freq n → G N ≤ freq n * φ (freq n))
    (hz : 0 < z) (hz' : z < 4*r) :
    InverseClock G x₀ z (doubledEnergy u 0) T u := by
  obtain ⟨d,hd,hd'⟩ := exists_between (show z/2 < 2*r by linarith only [hz'])
  have ht := (hw.modal hu).spend_moment ((half_pos hz).trans hd) hd'
    (smooth_moment hu ⟨le_rfl,hT⟩ _)
  obtain ⟨_,_,hi⟩ := continuous_cost hu hT hw hb hg hm hG hz hz'
  exact inverse_clock_of_estimates (valid hu hT) hb hg hm hz
    (cutoff_cost (valid hu hT) hb ht hz (by linarith only [hd]) hG)
    (hi.mono fun _ h => h.1)
    ((positive_clock hu hT hw hb hm hG hz hz').mono fun _ h => h.2)

theorem generalized_envelope_clock (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hw : Data φ r u₀ u₁) (hb : unbounded T u) (hK : 0 ≤ K)
    (hz : 0 < z) (hz' : z < 4*r) :
    InverseClock (costEnvelope φ K) 0 z (doubledEnergy u 0) T u :=
  generalized_clock hu hT (hw.floor hu hT K) hb (costEnvelope_tendsto φ hK)
    ((costEnvelope_mono φ hK).monotoneOn _)
    (Eventually.of_forall fun _ _ hn => costEnvelope_le φ hK hn) hz hz'

/-- For a continuous cost the generalized inverse attains the level.
The boundary correction is exactly the one in the peak clock. -/
theorem InverseClock.of_continuous (h : InverseClock G x₀ z D T u)
    (hg : Tendsto G atTop atTop) (hm : MonotoneOn G (Ici x₀))
    (hc : ContinuousOn G (Ici x₀)) (hz : 0 < z) :
    let N := fun h => costInverse G x₀ (I T u h/z)
    Tendsto N (𝓝[>] (0:ℝ)) atTop ∧
    ∃ B ≥ 0, ∀ᶠ h in 𝓝[>] (0:ℝ), I T u h = z * G (N h) ∧
      M u (T-h)^2 ≤ D * (N h)^2 + B ∧
      IntegrableOn (fun v => G v / v^3) (Ioi (N h)) ∧
      0 < costTail G (N h) ∧ z * costTail G (N h) ≤ D*h := by
  obtain ⟨ht,B,hB,he⟩ := h
  refine ⟨ht,B,hB,?_⟩
  filter_upwards [he,ht.eventually (eventually_gt_atTop x₀)] with h hh hx
  have hl : G x₀ ≤ I T u h/z := (lt_of_lt_costInverse le_rfl hx).le
  have heq : I T u h = z * G (costInverse G x₀ (I T u h/z)) := by
    rw [costInverse_eq hg hm hc hl, mul_div_cancel₀ _ hz.ne']
  refine ⟨heq,hh.2.1,hh.2.2.1,costTail_pos hg hm hh.1 hx.le hh.2.2.1,?_⟩
  apply le_trans _ hh.2.2.2
  rw [costTail, mul_sub, ← mul_div_assoc, ← heq, ← mul_assoc, mul_comm z 2]

#print axioms inverse_clock_of_estimates
#print axioms generalized_clock
#print axioms generalized_envelope_clock
#print axioms InverseClock.of_continuous

end Kirchhoff.Sharp
