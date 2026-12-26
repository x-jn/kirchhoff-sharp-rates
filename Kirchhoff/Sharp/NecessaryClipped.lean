module

public import Kirchhoff.Sharp.NecessaryEnvelope
public import Kirchhoff.Sharp.NecessaryPhysical
public import Kirchhoff.Sharp.NecessaryPositive

@[expose] public section

/-!
# An integral clock without a crossing frequency

Only the positive part of the difference between the spectral cost
and the current accumulated mass contributes. The full half-line
formula for the monotone envelope needs no regularity assumption on
the given weight. Finiteness of the integral is part of the theorem.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter MeasureTheory Necessary
open scoped Topology

variable {X : Flow} {T d r z x₀ K : ℝ} {φ G : ℝ → ℝ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

theorem positive_tail (h : X.Valid T) (hu : X.Unbounded T) (hs : TailData X φ d)
    (hm : MonotoneOn G (Ici x₀))
    (hG : ∀ᶠ N in atTop, ∀ n, N ≤ freq n → G N ≤ freq n * φ (freq n))
    (hz : 0 < z) (hz' : z < 2*d) :
    ∀ᶠ y in 𝓝[>] (0:ℝ),
      IntegrableOn (fun v => max (z*G v - X.F (T-y)) 0 / v^3) (Ioi x₀) ∧
      2 * (∫ v in Ioi x₀, max (z*G v - X.F (T-y)) 0 / v^3) ≤ X.E*y := by
  obtain ⟨z',hz₁,hz₂⟩ := exists_between hz'
  obtain ⟨b,hb,hbT,hcut⟩ := uniform_cutoff h hu hs hG hz hz₁ hz₂
  obtain ⟨N,hC,hN,hN'⟩ := (hcut.and ((eventually_ge_atTop x₀).and
    (eventually_gt_atTop (0:ℝ)))).exists
  have hf := cumulative_diverges h hu
  have hdiv : Tendsto (fun y => X.F (T-y)) (𝓝[>] (0:ℝ)) atTop :=
    tendsto_atTop.mpr fun w => Flow.remaining_eventually (T := T)
      (P := fun _ t => w ≤ X.F t) (tendsto_atTop.mp hf w)
  filter_upwards [Ioo_mem_nhdsGT hb, hdiv.eventually (eventually_ge_atTop (z * G N))]
    with y hy hy'
  have ht : T-y ∈ Ico 0 T := ⟨sub_nonneg.mpr (hy.2.le.trans hbT),sub_lt_self T hy.1⟩
  obtain ⟨hi,hb'⟩ := ClockIntegral.positive_exact h hu ht hz hz₁ hN'
    (hm.mono (Ici_subset_Ici.mpr hN)) (hC y hy)
  rw [sub_sub_cancel] at hb'
  let f := fun v => max (z*G v - X.F (T-y)) 0 / v^3
  have he : ∀ v ∈ Ioc x₀ N, f v = 0 := by
    intro v hv
    have hl := (mul_le_mul_of_nonneg_left (hm hv.1.le hN hv.2) hz.le).trans hy'
    exact (congrArg (· / v^3) (max_eq_right (sub_nonpos.mpr hl))).trans (zero_div _)
  have h₁ : IntegrableOn f (Ioc x₀ N) := integrableOn_zero.congr_fun
    (fun x hx => (he x hx).symm) measurableSet_Ioc
  rw [← Ioc_union_Ioi_eq_Ioi hN]
  refine ⟨h₁.union hi,?_⟩
  rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi h₁ hi,
    setIntegral_eq_zero_of_forall_eq_zero he, zero_add]
  exact hb'

/-- A single functional inequality on the physical accumulated
mass. The cost G need not tend to infinity. -/
theorem positive_clock (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hw : Data φ r u₀ u₁) (hb : unbounded T u) (hm : MonotoneOn G (Ici x₀))
    (hG : ∀ᶠ N in atTop, ∀ n, N ≤ freq n → G N ≤ freq n * φ (freq n))
    (hz : 0 < z) (hz' : z < 4*r) :
    ∀ᶠ y in 𝓝[>] (0:ℝ),
      IntegrableOn (fun v => max (z*G v - I T u y) 0 / v^3) (Ioi x₀) ∧
      2 * (∫ v in Ioi x₀, max (z*G v - I T u y) 0 / v^3) ≤ doubledEnergy u 0*y := by
  obtain ⟨d,hd,hd'⟩ := exists_between (show z/2 < 2*r by linarith only [hz'])
  have ht := (hw.modal hu).spend_moment ((half_pos hz).trans hd) hd'
    (smooth_moment hu ⟨le_rfl,hT⟩ _)
  have hh := positive_tail (valid hu hT) hb ht hm hG hz (by linarith only [hd])
  have hi (y : ℝ) : (Flow.physical T u).F (T-y) = I T u y := rfl
  have he : (Flow.physical T u).E = doubledEnergy u 0 := rfl
  simpa only [hi,he] using hh

/-- The envelope clock applies to arbitrary real spectral weights.
The logarithmic floor K is free and does not cost any radius. -/
theorem envelope_clock (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hw : Data φ r u₀ u₁) (hb : unbounded T u) (hK : 0 ≤ K)
    (hz : 0 < z) (hz' : z < 4*r) :
    ∀ᶠ y in 𝓝[>] (0:ℝ),
      IntegrableOn (fun v => max (z*costEnvelope φ K v - I T u y) 0 / v^3) (Ioi 0) ∧
      2 * (∫ v in Ioi 0, max (z*costEnvelope φ K v - I T u y) 0 / v^3) ≤
        doubledEnergy u 0*y :=
  positive_clock hu hT (hw.floor hu hT K) hb ((costEnvelope_mono φ hK).monotoneOn _)
    (Eventually.of_forall fun _ _ hn => costEnvelope_le φ hK hn) hz hz'

#print axioms positive_tail
#print axioms positive_clock
#print axioms envelope_clock

end Kirchhoff.Sharp
