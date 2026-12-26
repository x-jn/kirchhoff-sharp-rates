module

public import Kirchhoff.Numerals
public import Kirchhoff.Sharp.Bands
public import Kirchhoff.Sharp.ScheduleWindow
public import Kirchhoff.Sharp.Inverse
public import Kirchhoff.Sharp.Integral

@[expose] public section

/-!
# Power-logarithmic rates from physical time bands

All comparisons refer to one partition. The uniform contraction is used
only in comparing the tail duration to the first term of that tail.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary Gevrey
open scoped Topology

variable {L : Shift} {a T R γ b : ℝ} {φ : ℝ → ℝ} {d : ℕ → ℝ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ} {i : ℝ → ℕ}

theorem geometric_duration (hR : R < 1) (hs : ∀ j, L.w (j+1) ≤ L.w j * R) (j : ℕ) :
    L.w j ≤ tail L.w j ∧ tail L.w j ≤ (1-R)⁻¹ * L.w j := by
  have hr : 0 < R := by simpa only [L.initial,one_mul] using (L.positive (0+1)).trans_le (hs 0)
  have hc := sum_from L.sums j
  have hg := summable_geometric_of_lt_one hr.le hR
  constructor
  · simpa only [Nat.add_zero,tail] using hc.le_tsum 0 (fun k _ => (L.positive (j+k)).le)
  · have hu := hc.tsum_le_tsum (Shift.geometric_shift hs j) (hg.mul_left (L.w j))
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr.le hR, mul_comm (L.w j)] at hu
    exact hu

theorem Window.samples (hW : Window a L φ) (ha : 1 < a) :
    ∃ c > 0, ∃ C > 0, ∀ j : ℕ,
      c * L.w j ≤ φ (a^j) / a^j ∧ φ (a^j) / a^j ≤ C * L.w j := by
  obtain ⟨c,hc,C,hC,h⟩ := hW 1 one_pos 1 one_pos
  refine ⟨c,hc,C,hC,fun j => ?_⟩
  have hp := pow_pos (zero_lt_one.trans ha) j
  obtain ⟨hl,hu⟩ := h j (a^j) (by simp) (by simp)
  rw [le_div_iff₀ hp,div_le_iff₀ hp]
  exact ⟨by convert hl using 1; ring, by convert hu using 1; ring⟩

theorem Bands.short_tail (h : Bands a L.w T u d i) (hT : 0 < T)
    (hR : R < 1) (hs : ∀ j, L.w (j+1) ≤ L.w j * R) :
    Comparable (𝓝[<] T) (fun t => T-t) (fun t => L.w (i t)) := by
  apply (h.remaining hT).trans
  refine ⟨1,one_pos,(1-R)⁻¹, inv_pos.mpr (sub_pos.mpr hR), Eventually.of_forall fun t => ?_⟩
  simpa only [one_mul] using geometric_duration hR hs (i t)

theorem Bands.power_clock (h : Bands a L.w T u d i) (ha : 1 < a) (hT : 0 < T)
    (hW : Window a L (weight γ b)) (hR : R < 1) (hs : ∀ j, L.w (j+1) ≤ L.w j * R) :
    Comparable (𝓝[<] T) (fun t => T-t) (fun t =>
      (a ^ i t) ^ (γ-1) * log (a ^ i t) ^ b) := by
  apply (h.short_tail hT hR hs).trans
  refine Comparable.trans (Comparable.symm ?_) (window_to_powerLog γ b (h.frequency ha))
  obtain ⟨c,hc,C,hC,hq⟩ := hW.samples ha
  exact ⟨c,hc,C,hC,Eventually.of_forall fun t => hq (i t)⟩

section
attribute [local instance] Kirchhoff.numeralTwo Kirchhoff.numeralFour

/-- Physical rates. The time-integrated norm is parametrized by remaining time. -/
def Rates (γ b T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ σ : ℝ, 0 < σ → Comparable (𝓝[<] T) (Z σ u) (fun t => ratePow γ b (4*σ) (T-t))) ∧
  Comparable (𝓝[<] T) (M u) (fun t => rate γ b (T-t)) ∧
  Comparable (𝓝[>] (0:ℝ)) (I T u)
    (fun h => h ^ (-(1+γ)/(1-γ)) * (log (1/h)) ^ (2*b/(1-γ)))

end

theorem Bands.power_rates (h : Bands a L.w T u d i) (ha : 1 < a)
    (hT : 0 < T) (hu : SmoothSolution u T u₀ u₁) (hγ : 0 < γ) (hγ' : γ < 1)
    (hW : Window a L (weight γ b)) (hR : R < 1) (hs : ∀ j, L.w (j+1) ≤ L.w j * R) :
    Rates γ b T u := by
  have he := h.power_clock ha hT hW hR hs
  have hf := h.frequency ha
  have hm := (h.mass ha hT).trans (clock_inverse hγ' hf he)
  refine ⟨fun _ hσ => clock_moment hγ' hf he (h.moment hT hσ), hm,
    mass_primitive_remaining (valid hu hT) hγ hγ' ?_⟩
  have H : Tendsto (fun x => T-x) (𝓝[>] (0:ℝ)) (𝓝[<] T) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hi : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id'.mpr nhdsWithin_le_nhds
      simpa only [sub_zero] using hi.const_sub T
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_lt_self T ht
  change Comparable (𝓝[>] (0:ℝ)) (fun h => M u (T-h)) (rate γ b)
  simpa only [sub_sub_cancel] using hm.comp H

#print axioms Bands.power_rates

end Kirchhoff.Sharp
