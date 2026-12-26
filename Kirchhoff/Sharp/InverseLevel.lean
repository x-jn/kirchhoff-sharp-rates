module

public import Kirchhoff.Numerals
public import Kirchhoff.Sharp.InverseSampleTail

@[expose] public section

/-!
# The exact integrated level clock on the half-line

The functional of the integrated observation contains no generalized
inverse. Its comparison with the clock at that inverse survives every
jump of the sampled cost.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary Gevrey MeasureTheory
open scoped Topology

variable {a K x z : ℝ} {L : Shift} {φ G : ℝ → ℝ}

section
attribute [local instance] Kirchhoff.numeralTwo

/-- The same positive-part integral that occurs in the universal bound. -/
def levelTail (G : ℝ → ℝ) (z B : ℝ) : ℝ :=
  2 * (∫ v in Ioi (0:ℝ), max (z*G v-B) 0 / v^3)

end

theorem levelTail_at_cost (hg : Monotone G) (hz : 0 < z) (hx : 0 < x)
    (hi : IntegrableOn (fun v => G v / v^3) (Ioi x)) :
    IntegrableOn (fun v => max (z*G v-z*G x) 0 / v^3) (Ioi 0) ∧
    levelTail G z (z*G x) = z * costTail G x := by
  let f := fun v => max (z*G v-z*G x) 0 / v^3
  have he₁ : ∀ v ∈ Ioc 0 x, f v = 0 := by
    intro v hv
    have h := mul_le_mul_of_nonneg_left (hg hv.2) hz.le
    unfold f
    rw [max_eq_right (sub_nonpos.mpr h), zero_div]
  have hi₁ : IntegrableOn f (Ioc 0 x) :=
    integrableOn_zero.congr_fun (fun v hv => (he₁ v hv).symm) measurableSet_Ioc
  have he₂ : EqOn f (fun v => z * (G v / v^3 - G x / v^3)) (Ioi x) := by
    intro v hv
    have h := mul_le_mul_of_nonneg_left (hg hv.le) hz.le
    unfold f
    rw [max_eq_left (sub_nonneg.mpr h), sub_div, mul_div_assoc, mul_div_assoc, ← mul_sub]
  obtain ⟨hc,hc'⟩ := ClockIntegral.inverse_cube hx (G x)
  have hi₂' : IntegrableOn (fun v => z * (G v / v^3 - G x / v^3)) (Ioi x) :=
    (hi.sub hc).const_mul z
  have hi₂ : IntegrableOn f (Ioi x) := hi₂'.congr_fun he₂.symm measurableSet_Ioi
  change IntegrableOn f (Ioi 0) ∧ 2 * (∫ v in Ioi (0:ℝ), f v) = z * costTail G x
  rw [← Ioc_union_Ioi_eq_Ioi hx.le]
  refine ⟨hi₁.union hi₂,?_⟩
  rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi₁ hi₂,
    setIntegral_eq_zero_of_forall_eq_zero he₁,zero_add,
    setIntegral_congr_fun measurableSet_Ioi he₂,integral_const_mul,
    integral_sub hi hc,costTail,← hc']
  ring

theorem levelTail_antitone {B C : ℝ} (h : B ≤ C)
    (hi : IntegrableOn (fun v => max (z*G v-B) 0 / v^3) (Ioi 0))
    (hj : IntegrableOn (fun v => max (z*G v-C) 0 / v^3) (Ioi 0)) :
    levelTail G z C ≤ levelTail G z B := by
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  apply setIntegral_mono_on hj hi measurableSet_Ioi
  intro v hv
  exact div_le_div_of_nonneg_right (max_le_max (sub_le_sub_left h _) le_rfl)
    (pow_nonneg hv.le 3)

/-- The infimum need not itself belong to the superlevel set. -/
theorem levelTail_bracket {B : ℝ} (hg : Tendsto G atTop atTop) (hm : Monotone G)
    (hz : 0 < z) (hn : 0 < costInverse G 0 (B/z))
    (hi : IntegrableOn (fun v => G v / v^3) (Ioi (1/2 * costInverse G 0 (B/z)))) :
    let N := costInverse G 0 (B/z)
    IntegrableOn (fun v => max (z*G v-B) 0 / v^3) (Ioi 0) ∧
    z * costTail G (2*N) ≤ levelTail G z B ∧ levelTail G z B ≤ z * costTail G (1/2 * N) := by
  have hm' := hm.monotoneOn (Ici 0)
  have hh : (0:ℝ) < 1/2 := by norm_num
  have h₁ := mul_lt_of_lt_one_left hn (show (1:ℝ)/2 < 1 by norm_num)
  have h₂ := lt_mul_of_one_lt_left hn one_lt_two
  have i := hi.mono_set (Ioi_subset_Ioi h₁.le)
  have hy := (costInverse_integral hg hm' hz hn i).1
  have hl₀ := (div_le_iff₀' hz).mp (le_of_costInverse_lt hg hm' h₂)
  have hu₀ := (lt_div_iff₀' hz).mp (lt_of_lt_costInverse (mul_pos hh hn).le h₁)
  obtain ⟨i₂,e₂⟩ := levelTail_at_cost hm hz (mul_pos zero_lt_two hn)
    (i.mono_set (Ioi_subset_Ioi h₂.le))
  obtain ⟨i₁,e₁⟩ := levelTail_at_cost hm hz (mul_pos hh hn) hi
  have h₃ := levelTail_antitone hl₀ hy i₂
  have h₄ := levelTail_antitone hu₀.le i₁ hy
  rw [e₂] at h₃
  rw [e₁] at h₄
  exact ⟨hy,h₃,h₄⟩

theorem Window.sampled_level_tail {α : Type*} {l : Filter α} {Y : α → ℝ}
    (hw : Window a L φ) (ha : 1 < a) (hg : 1 < a * L.d) (hK : 0 ≤ K) (hz : 0 < z)
    (ht : Tendsto (fun t => costInverse (costEnvelope φ K) 0 (Y t/z)) l atTop) :
    let G := costEnvelope φ K
    let N := fun t => costInverse G 0 (Y t / z)
    (∀ᶠ t in l, IntegrableOn (fun v => max (z*G v-Y t) 0 / v^3) (Ioi 0)) ∧
      Comparable l (fun t => levelTail G z (Y t)) (fun t => costTail G (N t)) := by
  let G := costEnvelope φ K
  let N := fun t => costInverse G 0 (Y t/z)
  have hm := costEnvelope_mono φ hK
  have hG := costEnvelope_tendsto φ hK
  have hp := ht.eventually (eventually_gt_atTop 0)
  have hi := (hw.adjusted_sampled_tail ha hg hK).1
  have hh : (0:ℝ) < 1/2 := by norm_num
  have hY : ∀ᶠ t in l, IntegrableOn (fun v => max (z*G v-Y t) 0 / v^3) (Ioi 0) ∧
      z * costTail G (2*N t) ≤ levelTail G z (Y t) ∧
      levelTail G z (Y t) ≤ z * costTail G (1/2 * N t) := by
    filter_upwards [hp,(ht.const_mul_atTop hh).eventually hi] with t h₀ h₁
    exact levelTail_bracket hG hm hz h₀ h₁
  obtain ⟨m,hm₀,_,_,hl⟩ := hw.sampled_tail_scale ha hg hK zero_lt_two
  obtain ⟨_,_,C,hC,hu⟩ := hw.sampled_tail_scale ha hg hK hh
  refine ⟨hY.mono fun _ h => h.1,z*m,by positivity,z*C,by positivity,?_⟩
  filter_upwards [hY,ht.eventually hl,ht.eventually hu] with t hy hl' hu'
  rw [mul_assoc,mul_assoc z C]
  exact ⟨(mul_le_mul_of_nonneg_left hl'.1 hz.le).trans hy.2.1,
    hy.2.2.trans (mul_le_mul_of_nonneg_left hu'.2 hz.le)⟩

#print axioms levelTail_at_cost
#print axioms levelTail_antitone
#print axioms levelTail_bracket
#print axioms Window.sampled_level_tail

end Kirchhoff.Sharp
