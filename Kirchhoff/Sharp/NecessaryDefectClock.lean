module

public import Kirchhoff.Sharp.NecessaryDefectCutoff
public import Kirchhoff.Sharp.NecessaryPositive

@[expose] public section

/-!
# Necessary clocks controlled by the escaping energy

Replacing the energy by a strict upper bound on the defect does not
shrink the admissible range of spectral multipliers.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary MeasureTheory
open scoped Topology

variable {X : Flow} {T D x₀ z r : ℝ} {φ G : ℝ → ℝ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

private theorem DefectBudget.passages (hD : DefectBudget (Flow.physical T u) T D)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (hw : Data φ r u₀ u₁)
    (hb : unbounded T u)
    (hG : ∀ᶠ N in atTop, ∀ n, N ≤ freq n → G N ≤ freq n * φ (freq n))
    (hz : 0 < z) (hz' : z < 4*r) :
    let X := Flow.physical T u
    ∃ b > 0, b ≤ T ∧ ∀ᶠ N in atTop, ∀ y ∈ Ioo 0 b, ∀ x ≥ N, ∀ v ∈ Ico (T-y) T,
      X.F v ≤ z * G x → X.M2 v ≤ D * x^2 := by
  let X := Flow.physical T u
  obtain ⟨a,ha,hcut⟩ := hD.cutoff hu hT hw hb hG hz hz'
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp hcut
  refine ⟨min a T,lt_min ha hT,min_le_right ..,?_⟩
  filter_upwards [eventually_ge_atTop N₀] with N h₀ y hy x hx v hv hF
  have hv' : T-v ∈ Ioo 0 a :=
    ⟨sub_pos.mpr hv.2, by linarith only [hv.1,hy.2,show min a T ≤ a from min_le_left ..]⟩
  have hc : X.F (T-(T-v)) ≤ z * G x → X.M2 (T-(T-v)) ≤ D*x^2 :=
    hN₀ x (h₀.trans hx) _ hv'
  rw [sub_sub_cancel] at hc
  exact hc hF

theorem DefectBudget.positive_clock (hD : DefectBudget (Flow.physical T u) T D)
    (hpos : 0 < D) (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hw : Data φ r u₀ u₁) (hb : unbounded T u) (hm : MonotoneOn G (Ici x₀))
    (hG : ∀ᶠ N in atTop, ∀ n, N ≤ freq n → G N ≤ freq n * φ (freq n))
    (hz : 0 < z) (hz' : z < 4*r) :
    ∀ᶠ y in 𝓝[>] (0:ℝ),
      IntegrableOn (fun v => max (z*G v - I T u y) 0 / v^3) (Ioi x₀) ∧
      2 * (∫ v in Ioi x₀, max (z*G v - I T u y) 0 / v^3) ≤ D*y := by
  let X := Flow.physical T u
  have h : X.Valid T := valid hu hT
  obtain ⟨b,hb₀,hbT,hcut⟩ := hD.passages hu hT hw hb hG hz hz'
  have he (y : ℝ) : I T u y = X.F (T-y) := rfl
  simp only [he]
  obtain ⟨N,hC,hN,hN'⟩ := (hcut.and ((eventually_ge_atTop x₀).and
    (eventually_gt_atTop (0:ℝ)))).exists
  have hf := cumulative_diverges h hb
  have hdiv : Tendsto (fun y => X.F (T-y)) (𝓝[>] (0:ℝ)) atTop :=
    tendsto_atTop.mpr fun w => Flow.remaining_eventually (T := T)
      (P := fun _ t => w ≤ X.F t) (tendsto_atTop.mp hf w)
  filter_upwards [Ioo_mem_nhdsGT hb₀, hdiv.eventually (eventually_ge_atTop (z * G N))]
    with y hy hy'
  have ht : T-y ∈ Ico 0 T := ⟨sub_nonneg.mpr (hy.2.le.trans hbT),sub_lt_self T hy.1⟩
  obtain ⟨hi,hb'⟩ := ClockIntegral.positive_part h hb ht hpos hz hN'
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

theorem DefectBudget.continuous_cost (hD : DefectBudget (Flow.physical T u) T D)
    (hpos : 0 < D) (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hw : Data φ r u₀ u₁) (hb : unbounded T u)
    (hg : Tendsto G atTop atTop) (hm : MonotoneOn G (Ici x₀))
    (hG : ∀ᶠ N in atTop, ∀ n, N ≤ freq n → G N ≤ freq n * φ (freq n))
    (hz : 0 < z) (hz' : z < 4*r) :
    ∃ a > 0, ∀ᶠ N in atTop, IntegrableOn (fun v => G v / v^3) (Ioi N) ∧
      ∀ h ∈ Ioo 0 a, I T u h ≤ z * G N →
        2*z * (∫ v in Ioi N, G v / v^3) ≤ D*h + I T u h/N^2 := by
  let X := Flow.physical T u
  have h : X.Valid T := valid hu hT
  obtain ⟨b,hb₀,hbT,hcut⟩ := hD.passages hu hT hw hb hG hz hz'
  have he (y : ℝ) : I T u y = X.F (T-y) := rfl
  simp only [he]
  have hlevel := (hg.const_mul_atTop hz).eventually (eventually_ge_atTop (X.F (T-b/2)))
  refine ⟨b,hb₀,?_⟩
  filter_upwards [eventually_ge_atTop x₀, hcut, eventually_gt_atTop 0,
    hg.eventually (eventually_ge_atTop 0), hlevel] with N hx hC hN hp hL
  have aux (y : ℝ) (hy : y ∈ Ioo 0 b) (hl : X.F (T-y) ≤ z * G N) :
      IntegrableOn (fun v => G v / v^3) (Ioi N) ∧
      2*z * (∫ v in Ioi N, G v / v^3) ≤ D*y + X.F (T-y)/N^2 := by
    have ht : T-y ∈ Ico 0 T := ⟨sub_nonneg.mpr (hy.2.le.trans hbT),
      sub_lt_self T hy.1⟩
    have hh := ClockIntegral.bound h hb ht hpos hz hN hp (hm.mono (Ici_subset_Ici.mpr hx))
      hl (fun x hx' _ => hC y hy x hx')
    rwa [sub_sub_cancel] at hh
  exact ⟨(aux (b/2) ⟨half_pos hb₀,half_lt_self hb₀⟩ hL).1,
    fun y hy hl => (aux y hy hl).2⟩

#print axioms DefectBudget.positive_clock
#print axioms DefectBudget.continuous_cost

end Kirchhoff.Sharp
