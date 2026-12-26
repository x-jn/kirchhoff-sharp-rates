module

public import Kirchhoff.Sharp.NecessaryWeight

@[expose] public section

/-!
# Negligibility of the modal endpoint without weighted data

A constant weight at an arbitrary fixed radius gives a cutoff proportional
to the accumulated mass. After taking the time limit we may send this
radius to infinity. Only the initial second spectral moment is needed.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {X : Flow} {T : ℝ}

private theorem mass_sq_ratio (h : X.Valid T) (hu : X.Unbounded T) :
    Tendsto (fun t => X.M2 t / (X.F t)^2) (𝓝[<] T) (𝓝 0) := by
  have hf := cumulative_diverges h hu
  have hi : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T := Ico_mem_nhdsLT h.positive
  have hq : Tendsto (fun t => (|X.b 0| + X.F t) / X.F t) (𝓝[<] T) (𝓝 1) := by
    have h₁ := (hf.const_div_atTop |X.b 0|).add_const (1:ℝ)
    rw [zero_add] at h₁
    apply h₁.congr'
    filter_upwards [hf.eventually (eventually_gt_atTop 0)] with t ht
    rw [add_div, div_self ht.ne']
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩
  · exact hi.mono fun _ ht => hb.trans_le (div_nonneg (h.nonneg ht) (sq_nonneg _))
  have hd : Tendsto (fun d : ℝ => X.E * (1/d)^2) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).const_mul X.E
  obtain ⟨d,hd₁,hd₂⟩ := ((eventually_gt_atTop 0).and (hd.eventually_lt_const hb)).exists
  have hw : TailData X (fun _ => 1) d := by
    refine ((h.mass 0 h.zero).summable.mul_left (exp d)).congr ?_
    intro n
    rw [mul_one, mul_left_comm, mul_assoc]
  obtain ⟨A, _, hs⟩ := real_split h hw
  have ht := Flow.Bootstrap.scaled (Q := fun t => |X.b 0| + X.F t) hf hq
    (hi.mono fun t ht => add_nonneg (abs_nonneg _) (h.F_nonneg ht))
    (by norm_num : (0:ℝ) < 2) hd₁ X.E A
  simp only [Real.rpow_two] at ht
  filter_upwards [hi, ht.eventually_lt_const hd₂] with t ht hlim
  apply lt_of_le_of_lt _ hlim
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply hs _ _ _ ht _ (fun n => h.coarse_bound n ht)
  intro n hn
  rw [mul_one]
  exact (div_le_iff₀' hd₁).mp hn

/-- For any singular smooth trajectory M is little-o of its integrated
square, with no spectral weight assumption. -/
theorem mass_ratio (h : X.Valid T) (hu : X.Unbounded T) :
    Tendsto (fun t => X.M t / X.F t) (𝓝[<] T) (𝓝 0) := by
  have hm := (mass_sq_ratio h hu).sqrt
  rw [Real.sqrt_zero] at hm
  apply hm.congr'
  filter_upwards [Ico_mem_nhdsLT h.positive] with t ht
  rw [Real.sqrt_div (h.nonneg ht), Real.sqrt_sq (h.F_nonneg ht)]
  rfl

/-- The corrected one-mode exponent is asymptotically half the
coarse exponent, for every singular smooth trajectory. -/
theorem modal_ratio (h : X.Valid T) (hu : X.Unbounded T) :
    Tendsto (fun t => ((|X.b 0| + |X.b t| + X.F t) / 2) / X.F t)
      (𝓝[<] T) (𝓝 (1/2)) := by
  apply Flow.Bootstrap.sharp_ratio (cumulative_diverges h hu)
  apply squeeze_zero' _ _ (mass_ratio h hu)
  · filter_upwards [Ico_mem_nhdsLT h.positive] with t ht
    exact div_nonneg (abs_nonneg _) (h.F_nonneg ht)
  filter_upwards [Ico_mem_nhdsLT h.positive] with t ht
  exact div_le_div_of_nonneg_right (h.mode_bound.endpoint t ht) (h.F_nonneg ht)

#print axioms mass_ratio
#print axioms modal_ratio

end Kirchhoff.Sharp
