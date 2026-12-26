module

public import Kirchhoff.Sharp.InverseBandIntegral
public import Kirchhoff.Sharp.InverseEnvelopeEffective
public import Kirchhoff.Sharp.AsymptoticInverse

@[expose] public section

/-!
# Sharpness of the generalized frequency cutoff

A cost comparable to x φ(x), for eventually positive nondecreasing φ,
can be inverted up to fixed factors even when the remaining-time tail
has no such property. Monotone cost functions with jumps are allowed.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary Gevrey
open scoped Topology

variable {α : Type*} {l : Filter α} {X Y : α → ℝ} {G φ : ℝ → ℝ} {x₀ y₀ z : ℝ}

theorem Comparable.inverse_cost (h : Comparable l Y (fun t => X t * φ (X t)))
    (hx : Tendsto X l atTop) (hp : 0 < φ x₀) (hm : MonotoneOn φ (Ici x₀))
    (hg : Tendsto G atTop atTop) (hgm : MonotoneOn G (Ici y₀))
    (hG : Comparable atTop G (fun x => x * φ x)) (hz : 0 < z) :
    Comparable l (fun t => costInverse G y₀ (Y t / z)) X := by
  obtain ⟨m,hm₀,C,hC,he⟩ := h
  obtain ⟨p,hp₀,P,hP,hcost⟩ := hG
  let A := min 1 (m/2/(P*z))
  let B := max 1 (C/(p*z))
  have hA : 0 < A := lt_min one_pos (by positivity)
  have hB : 0 < B := one_pos.trans_le (le_max_left ..)
  have hA' : A * (P*z) < m :=
    ((le_div_iff₀ (mul_pos hP hz)).mp (min_le_right ..)).trans_lt (half_lt_self hm₀)
  have hB' : C ≤ B * (p*z) := (div_le_iff₀ (mul_pos hp₀ hz)).mp (le_max_right ..)
  have ha := hx.const_mul_atTop hA
  have hb := hx.const_mul_atTop hB
  refine ⟨A,hA,B,hB,?_⟩
  filter_upwards [he, ha.eventually hcost, hb.eventually hcost,
    hx.eventually (eventually_gt_atTop 0), ha.eventually (eventually_ge_atTop x₀),
    hb.eventually (eventually_ge_atTop y₀)] with t ht ha' hb' hx' hxA hyB
  have h₁ := mul_le_of_le_one_left hx'.le (show A ≤ 1 from min_le_left ..)
  have h₂ := le_mul_of_one_le_left hx'.le (show 1 ≤ B from le_max_left ..)
  have hφ := hp.trans_le (hm le_rfl (hxA.trans h₁) (hxA.trans h₁))
  have hpos := mul_pos hx' hφ
  constructor
  · by_contra! hlt
    have hle := (div_le_iff₀ hz).mp (le_of_costInverse_lt hg hgm hlt)
    apply hle.not_gt
    calc
      _ ≤ P * (A*X t * φ (A*X t)) * z := mul_le_mul_of_nonneg_right ha'.2 hz.le
      _ ≤ P * (A*X t * φ (X t)) * z :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hm hxA (hxA.trans h₁) h₁) (mul_pos hA hx').le) hP.le) hz.le
      _ = A * (P*z) * (X t * φ (X t)) := by ring
      _ < _ := (mul_lt_mul_of_pos_right hA' hpos).trans_le ht.1
  · apply costInverse_le hyB
    apply (div_le_iff₀ hz).mpr
    calc
      _ ≤ B * (p*z) * (X t * φ (X t)) := ht.2.trans (mul_le_mul_of_nonneg_right hB' hpos.le)
      _ = p * (B*X t * φ (X t)) * z := by ring
      _ ≤ p * (B*X t * φ (B*X t)) * z :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hm (hxA.trans h₁) ((hxA.trans h₁).trans h₂) h₂)
            (mul_pos hB hx').le) hp₀.le) hz.le
      _ ≤ _ := mul_le_mul_of_nonneg_right hb'.1 hz.le

variable {a T : ℝ} {L : Shift} {d : ℕ → ℝ} {i : ℝ → ℕ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

theorem Bands.inverse_cost (h : Bands a L.w T u d i) (ha : 1 < a)
    (hg : 1 ≤ a * L.d) (hw : Window a L φ)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hp : 0 < φ x₀) (hm : MonotoneOn φ (Ici x₀)) (hz : 0 < z) :
    Comparable (𝓝[<] T)
      (fun t => costInverse (fun x => x * φ x) (max x₀ 0) (I T u (T-t) / z))
      (M u) := by
  obtain ⟨ht,hg'⟩ := spectral_cost_mono hp hm
  exact (h.integral_cost ha hg hw hu hT).inverse_cost
    (h.mass_limit ha hT) hp hm ht hg' (Comparable.refl _) hz

theorem Bands.inverse_minorant_cost (h : Bands a L.w T u d i) (ha : 1 < a)
    (hg : 1 ≤ a * L.d) (hw : Window a L φ)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (hz : 0 < z) :
    let N := fun t => costInverse (fun x => x * lowerWeight φ x) 1 (I T u (T-t) / z)
    Comparable (𝓝[<] T) (M u) N ∧
    ∀ σ > 0, Comparable (𝓝[<] T) (Z σ u) (fun t => (N t)^(4*σ)) := by
  have hx := (h.inverse_cost ha hg (hw.minorant ha hg) hu hT (hw.lowerWeight_pos ha hg one_pos)
    ((hw.lowerWeight_mono ha hg).mono (Ici_subset_Ioi.mpr one_pos)) hz).symm
  rw [max_eq_left one_pos.le] at hx
  have hp := hx.symm.pos ((h.mass_limit ha hT).eventually (eventually_gt_atTop 0))
  exact ⟨hx,fun _ hσ => (h.moment_at_mass ha hT hσ).trans (hx.rpow hp _)⟩

#print axioms Comparable.inverse_cost
#print axioms Bands.inverse_cost
#print axioms Bands.inverse_minorant_cost

end Kirchhoff.Sharp
