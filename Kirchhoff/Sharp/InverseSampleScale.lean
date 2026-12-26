module

public import Kirchhoff.Sharp.InverseBandMatching

@[expose] public section

/-!
# The cost level of the sampled generalized inverse

A window comparison controls the possible jump at a sample. Bracketing
the inverse on both sides identifies its cost up to constants without
evaluating a discontinuous function at an assumed point of equality.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary Gevrey
open scoped Topology

variable {a K V z : ℝ} {L : Shift} {φ : ℝ → ℝ}

/-- The two weights may have different comparison constants. -/
theorem Window.at_scale {ψ : ℝ → ℝ} (hφ : Window a L φ) (hψ : Window a L ψ)
    (ha : 1 < a) (hV : 0 < V) :
    Comparable atTop (fun x => ψ (V*x)) φ := by
  have ha' := one_pos.trans ha
  obtain ⟨c,hc,C,hC,h₁⟩ := hφ 1 one_pos a ha'
  obtain ⟨d,hd,D,hD,h₂⟩ := hψ V hV (V*a) (mul_pos hV ha')
  refine ⟨d/C,by positivity,D/c,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near hx ha
  have hx' : x ≤ a*a^j := by simpa only [pow_succ'] using hj'.le
  obtain ⟨hl,hu⟩ := h₁ j x (by simpa using hj) hx'
  obtain ⟨hl',hu'⟩ := h₂ j _ (mul_le_mul_of_nonneg_left hj hV.le)
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hx' hV.le)
  constructor
  · exact (mul_le_mul_of_nonneg_left hu (div_pos hd hC).le).trans
      (le_trans (le_of_eq (by field_simp)) hl')
  · exact hu'.trans (le_trans (le_of_eq (by field_simp))
      (mul_le_mul_of_nonneg_left hl (div_pos hD hc).le))

theorem Window.sampled_cost_scale (h : Window a L φ) (ha : 1 < a)
    (hg : 1 < a * L.d) (hK : 0 ≤ K) (hV : 0 < V) :
    Comparable atTop (fun x => costEnvelope φ K (V*x)) (fun x => x * φ x) := by
  have ht : Tendsto (fun x => V*x) atTop atTop := tendsto_id.const_mul_atTop hV
  have hs := (h.sampled_cost ha hg hK).comp ht
  have h₁ : Comparable atTop (fun x : ℝ => V*x) (fun x => x) :=
    ⟨V,hV,V,hV,Eventually.of_forall fun _ => ⟨le_rfl,le_rfl⟩⟩
  have h₂ := h.at_scale (h.minorant ha hg.le) ha hV
  obtain ⟨_,_,hcmp⟩ := h.lowerWeight_compare ha hg.le
  have h₃ : ∀ᶠ x in atTop, 0 ≤ φ x := (eventually_ge_atTop 1).mono
    fun x hx => ((hcmp x hx).1.trans_le (hcmp x hx).2.1).le
  exact hs.trans (h₁.mul h₂ (eventually_ge_atTop 0) h₃)

/-- A general input level is allowed, independent of any evolution. -/
theorem Window.sampled_inverse_level {α : Type*} {l : Filter α} {Y : α → ℝ}
    (h : Window a L φ) (ha : 1 < a) (hg : 1 < a * L.d)
    (hK : 0 ≤ K) (hz : 0 < z)
    (ht : Tendsto (fun t => costInverse (costEnvelope φ K) 0 (Y t / z)) l atTop) :
    let N := fun t => costInverse (costEnvelope φ K) 0 (Y t / z)
    Comparable l Y (fun t => N t * φ (N t)) := by
  let N := fun t => costInverse (costEnvelope φ K) 0 (Y t / z)
  obtain ⟨m,hm,_,_,h₁⟩ := h.sampled_cost_scale ha hg hK (show (0:ℝ) < 1/2 by norm_num)
  obtain ⟨_,_,C,hC,h₂⟩ := h.sampled_cost_scale ha hg hK zero_lt_two
  refine ⟨z*m,by positivity,z*C,by positivity,?_⟩
  filter_upwards [ht.eventually h₁,ht.eventually h₂,
    ht.eventually (eventually_gt_atTop 0)] with t hl hu hN
  change 0 < N t at hN
  have hl' := lt_of_lt_costInverse (by positivity : (0:ℝ) ≤ 1/2 * N t)
    (show 1/2 * N t < costInverse (costEnvelope φ K) 0 (Y t / z) from
      mul_lt_of_lt_one_left hN (by norm_num))
  have hu' := le_of_costInverse_lt (costEnvelope_tendsto φ hK)
    ((costEnvelope_mono φ hK).monotoneOn (Ici 0))
    (show costInverse (costEnvelope φ K) 0 (Y t / z) < 2 * N t from
      lt_mul_of_one_lt_left hN one_lt_two)
  rw [mul_assoc,mul_assoc z C]
  exact ⟨(le_div_iff₀' hz).mp (hl.1.trans hl'.le), (div_le_iff₀' hz).mp (hu'.trans hu.2)⟩

#print axioms Window.at_scale
#print axioms Window.sampled_cost_scale
#print axioms Window.sampled_inverse_level

end Kirchhoff.Sharp
