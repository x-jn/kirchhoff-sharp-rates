module

public import Kirchhoff.Sharp.Bands
public import Kirchhoff.Sharp.AsymptoticRadius

@[expose] public section

/-!
# The continuous clock of a banded construction

Every physical scale comparable to the active frequency gives the same
tail clock. In particular the norm itself can replace that frequency.
No comparison of the inverse functions at bounded multiples is used.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter MeasureTheory Necessary Gevrey
open scoped Topology

variable {a T x₀ V U : ℝ} {L : Shift} {φ : ℝ → ℝ} {d : ℕ → ℝ}
  {u : ℝ → ℝ → ℝ} {i : ℝ → ℕ} {u₀ u₁ : ℝ → ℝ}

theorem Window.tail_bounds (hW : Window a L φ) (ha : 1 < a) (hp : 0 < φ x₀)
    (hm : MonotoneOn φ (Ici x₀)) (hV : 0 < V) (hU : 0 < U) :
    ∃ c > 0, ∃ C > 0, ∀ (j : ℕ) (N : ℝ), x₀ ≤ N → V * a^j ≤ N → N ≤ U * a^j →
      IntegrableOn (fun y => φ y / y^2) (Ioi N) ∧
      c * tail L.w j ≤ continuousTail φ N ∧ continuousTail φ N ≤ C * tail L.w j := by
  obtain ⟨p,hp',q,hq,hφ⟩ := hW V hV U hU
  have ha' := zero_lt_one.trans ha
  have hl : 0 < 1-1/a := sub_pos.mpr ((div_lt_self one_pos ha))
  have hu := sub_pos.mpr ha
  refine ⟨(1-1/a)*(p/U), by positivity, (a-1)*(q/V), by positivity, ?_⟩
  intro j N hn h₁ h₂
  have hN := (mul_pos hV (pow_pos ha' j)).trans_le h₁
  let g := fun k : ℕ => φ (a^k*N)/(a^k*N)
  have hg (k : ℕ) : p/U * L.w (j+k) ≤ g k ∧ g k ≤ q/V * L.w (j+k) := by
    have h₃ : V * a^(j+k) ≤ a^k*N := by
      rw [pow_add, ← mul_assoc, mul_comm (a^k) N]
      exact mul_le_mul_of_nonneg_right h₁ (pow_pos ha' k).le
    have h₄ : a^k*N ≤ U * a^(j+k) := by
      rw [pow_add, ← mul_assoc, mul_comm (a^k) N]
      exact mul_le_mul_of_nonneg_right h₂ (pow_pos ha' k).le
    obtain ⟨h₅,h₆⟩ := hφ _ _ h₃ h₄
    have hw := L.positive (j+k)
    unfold g
    rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    constructor
    · apply le_trans (mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ p/U * L.w (j+k)))
      exact le_trans (le_of_eq (by field_simp)) h₅
    · apply h₆.trans
      exact le_trans (le_of_eq (by field_simp))
        (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ q/V * L.w (j+k)))
  have hs := sum_from L.sums j
  have hs' : Summable g := Summable.of_nonneg_of_le
    (fun k => (mul_pos (div_pos hp' hU) (L.positive _)).le.trans (hg k).1)
    (fun k => (hg k).2) (hs.mul_left (q/V))
  obtain ⟨hi,hlo,hup⟩ := continuousTail_bounds hs' ha hp hm hN hn
  refine ⟨hi, le_trans ?_ hlo, hup.trans ?_⟩
  · rw [mul_assoc, tail, ← tsum_mul_left (a := p/U)]
    exact mul_le_mul_of_nonneg_left
      ((hs.mul_left _).tsum_le_tsum (fun k => (hg k).1) hs') hl.le
  · rw [mul_assoc, tail, ← tsum_mul_left (a := q/V)]
    exact mul_le_mul_of_nonneg_left
      (hs'.tsum_le_tsum (fun k => (hg k).2) (hs.mul_left _)) hu.le

/-- The comparison holds on the full final time interval, including
all seams. The tail is integrable and strictly positive there. -/
theorem Bands.continuous_clock (hb : Bands a L.w T u d i) (ha : 1 < a) (hT : 0 < T)
    (hW : Window a L φ) (hp : 0 < φ x₀) (hm : MonotoneOn φ (Ici x₀)) :
    Tendsto (M u) (𝓝[<] T) atTop ∧
    (∀ᶠ t in 𝓝[<] T, IntegrableOn (fun y => φ y / y^2) (Ioi (M u t)) ∧
      0 < continuousTail φ (M u t)) ∧
    Comparable (𝓝[<] T) (fun t => T-t) (fun t => continuousTail φ (M u t)) := by
  have ht := hb.mass_limit ha hT
  obtain ⟨V,hV,U,hU,h⟩ := hb.mass ha hT
  obtain ⟨c,hc,C,hC,hw⟩ := hW.tail_bounds ha hp hm hV hU
  have h₁ := (h.and (ht.eventually (eventually_ge_atTop x₀))).mono
    fun t hx => hw (i t) _ hx.2 hx.1.1 hx.1.2
  refine ⟨ht, ?_, (hb.remaining hT).trans
    (Comparable.symm ⟨c,hc,C,hC,h₁.mono fun _ h' => h'.2⟩)⟩
  filter_upwards [h₁,ht.eventually (eventually_ge_atTop x₀),
    ht.eventually (eventually_gt_atTop 0)] with t h' hx hx'
  exact ⟨h'.1,(continuousTail_restrict hp hm hx' hx le_rfl h'.1).2.1⟩

/-- A second route to finiteness of the radius, using only the
constructed clock and the universal necessary bound on peaks. -/
theorem Bands.finite_radius (hb : Bands a L.w T u d i) (ha : 1 < a) (hT : 0 < T)
    (hW : Window a L φ) (hp : 0 < φ x₀) (hm : MonotoneOn φ (Ici x₀))
    (hu : SmoothSolution u T u₀ u₁) :
    IsLUB (radii φ u₀ u₁) (radius φ u₀ u₁) ∧
    ∃ C > 0, (∀ᶠ t in 𝓝[<] T, T-t ≤ C * continuousTail φ (M u t)) ∧
      radius φ u₀ u₁ ≤ C * max (doubledEnergy u 0 + 1) 2 ∧
      ∀ t ∈ Ico 0 T, radius φ (u t) (velocity u t) ≤ C * max (doubledEnergy u 0 + 1) 2 := by
  obtain ⟨ht,_,_,_,C,hC,h⟩ := hb.continuous_clock ha hT hW hp hm
  have hun : unbounded T u := by
    intro B
    exact ((eventually_mem_set.mpr (Ico_mem_nhdsLT hT)).and
      (ht.eventually (eventually_gt_atTop B))).exists
  have h' : ∀ᶠ h in 𝓝[>] (0:ℝ), h ≤ C * continuousTail φ (M u (T-h)) := by
    have hh := Flow.remaining_eventually (T := T)
      (P := fun _ t => T-t ≤ C * continuousTail φ (M u t)) (h.mono fun _ hx => hx.2)
    simpa only [sub_sub_cancel] using hh
  have hr := radius_le_of_tail_upper hu hT hun hp hm hC h'
  exact ⟨hr.1,C,hC,h.mono fun _ hx => hx.2, hr.2⟩

#print axioms Window.tail_bounds
#print axioms Bands.continuous_clock
#print axioms Bands.finite_radius

end Kirchhoff.Sharp
