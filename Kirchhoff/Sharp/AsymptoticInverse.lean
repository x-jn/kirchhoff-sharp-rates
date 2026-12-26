module

public import Kirchhoff.Sharp.NecessaryPositive

@[expose] public section

/-!
# The generalized inverse of an increasing spectral cost

A left endpoint of a superlevel set need not belong to that set. The
two one-sided comparisons below suffice for the exact integral identity.
Continuity is used only when asserting equality at the cutoff itself.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter MeasureTheory Necessary
open scoped Topology

variable {G : ℝ → ℝ} {x₀ x s z I₀ : ℝ}

/-- Lower endpoint of the cost superlevel inside the monotone region. -/
def costInverse (G : ℝ → ℝ) (x₀ s : ℝ) :=
  sInf {x | x₀ ≤ x ∧ s ≤ G x}

private theorem cost_inverse_nonempty (hg : Tendsto G atTop atTop) (x₀ s : ℝ) :
    {x | x₀ ≤ x ∧ s ≤ G x}.Nonempty :=
  ((eventually_ge_atTop x₀).and (hg.eventually (eventually_ge_atTop s))).exists

theorem costInverse_ge (hg : Tendsto G atTop atTop) (x₀ s : ℝ) :
    x₀ ≤ costInverse G x₀ s :=
  le_csInf (cost_inverse_nonempty hg x₀ s) fun _ hx => hx.1

theorem costInverse_le (hx : x₀ ≤ x) (hs : s ≤ G x) : costInverse G x₀ s ≤ x :=
  csInf_le ⟨x₀,fun _ h => h.1⟩ ⟨hx,hs⟩

theorem lt_of_lt_costInverse (hx : x₀ ≤ x) (h : x < costInverse G x₀ s) : G x < s :=
  lt_of_not_ge fun hs => h.not_ge (costInverse_le hx hs)

theorem le_of_costInverse_lt (hg : Tendsto G atTop atTop) (hm : MonotoneOn G (Ici x₀))
    (h : costInverse G x₀ s < x) : s ≤ G x := by
  obtain ⟨y,hy,hy'⟩ := exists_lt_of_csInf_lt (cost_inverse_nonempty hg x₀ s) h
  exact hy.2.trans (hm hy.1 (hy.1.trans hy'.le) hy'.le)

theorem costInverse_mono (hg : Tendsto G atTop atTop) (x₀ : ℝ) :
    Monotone (costInverse G x₀) := by
  intro s t hst
  exact le_csInf (cost_inverse_nonempty hg x₀ t)
    (fun _ h => costInverse_le h.1 (hst.trans h.2))

theorem costInverse_tendsto (hg : Tendsto G atTop atTop) (hm : MonotoneOn G (Ici x₀)) :
    Tendsto (costInverse G x₀) atTop atTop := by
  apply tendsto_atTop.mpr
  intro x
  filter_upwards [eventually_gt_atTop (G x)] with s hs
  exact le_of_not_gt fun hx => hs.not_ge (le_of_costInverse_lt hg hm hx)

theorem costInverse_eq (hg : Tendsto G atTop atTop) (hm : MonotoneOn G (Ici x₀))
    (hc : ContinuousOn G (Ici x₀)) (hs : G x₀ ≤ s) :
    G (costInverse G x₀ s) = s := by
  obtain ⟨y,hy,hy'⟩ := cost_inverse_nonempty hg x₀ s
  obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc hy (hc.mono Icc_subset_Ici_self)
    (show s ∈ Icc (G x₀) (G y) from ⟨hs,hy'⟩)
  have h₀ := costInverse_ge hg x₀ s
  apply le_antisymm ((hm h₀ hx.1 (costInverse_le hx.1 hx'.ge)).trans_eq hx')
  have ht := (hc _ h₀).tendsto.mono_left
    (nhdsWithin_mono _ (show Ioi (costInverse G x₀ s) ⊆ Ici x₀ from
      fun _ h => h₀.trans h.le))
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact le_of_costInverse_lt hg hm hy

/-- At a jump the boundary term uses the level I₀, with no choice of
a one-sided representative of G. -/
theorem costInverse_integral (hg : Tendsto G atTop atTop) (hm : MonotoneOn G (Ici x₀))
    (hz : 0 < z) (hN : 0 < costInverse G x₀ (I₀/z))
    (hi : IntegrableOn (fun v => G v / v^3) (Ioi (costInverse G x₀ (I₀/z)))) :
    let N := costInverse G x₀ (I₀/z)
    IntegrableOn (fun v => max (z * G v - I₀) 0 / v^3) (Ioi x₀) ∧
    2 * (∫ v in Ioi x₀, max (z * G v - I₀) 0 / v^3) =
      2*z * (∫ v in Ioi N, G v / v^3) - I₀/N^2 := by
  let N := costInverse G x₀ (I₀/z)
  let f := fun v => max (z * G v - I₀) 0 / v^3
  have h₀ : x₀ ≤ N := costInverse_ge hg x₀ _
  have he₁ : ∀ v ∈ Ioo x₀ N, f v = 0 := by
    intro v hv
    have h := (lt_div_iff₀' hz).mp (lt_of_lt_costInverse hv.1.le hv.2)
    unfold f
    rw [max_eq_right (sub_nonpos.mpr h.le), zero_div]
  have hi₁ : IntegrableOn f (Ioc x₀ N) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact integrableOn_zero.congr_fun (fun x hx => (he₁ x hx).symm) measurableSet_Ioo
  have he₂ : EqOn f (fun v => z * (G v / v^3) - I₀/v^3) (Ioi N) := by
    intro v hv
    have h := (div_le_iff₀' hz).mp (le_of_costInverse_lt hg hm hv)
    unfold f
    rw [max_eq_left (sub_nonneg.mpr h), sub_div, mul_div_assoc]
  obtain ⟨hc,hc'⟩ := ClockIntegral.inverse_cube hN I₀
  have hi₂' : IntegrableOn (fun v => z * (G v / v^3) - I₀/v^3) (Ioi N) :=
    (hi.const_mul z).sub hc
  have hi₂ : IntegrableOn f (Ioi N) := hi₂'.congr_fun he₂.symm measurableSet_Ioi
  change IntegrableOn f (Ioi x₀) ∧
    2 * (∫ v in Ioi x₀, f v) = 2*z * (∫ v in Ioi N, G v / v^3) - I₀/N^2
  rw [← Ioc_union_Ioi_eq_Ioi h₀]
  refine ⟨hi₁.union hi₂,?_⟩
  rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi₁ hi₂,
    integral_Ioc_eq_integral_Ioo, setIntegral_eq_zero_of_forall_eq_zero he₁, zero_add,
    setIntegral_congr_fun measurableSet_Ioi he₂,
    integral_sub (hi.const_mul z) hc, integral_const_mul, mul_sub, hc', mul_assoc]

#print axioms costInverse_mono
#print axioms costInverse_tendsto
#print axioms costInverse_eq
#print axioms costInverse_integral

end Kirchhoff.Sharp
