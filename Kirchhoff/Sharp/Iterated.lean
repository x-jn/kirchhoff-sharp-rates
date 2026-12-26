module

public import Kirchhoff.Sharp.General
public import Kirchhoff.Sharp.ScheduleIterBoundary
public import Kirchhoff.Sharp.InverseDoubleIntegral
public import Kirchhoff.Sharp.InverseIterIntegral
public import Kirchhoff.Sharp.InverseIterBridge
public import Kirchhoff.Sharp.InverseDouble

@[expose] public section

/-!
# Finite iterates of the logarithm

The comparison is at the specified logarithmic depth, both in the
estimates and in the obstruction at and below the critical exponent.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Set Filter Gevrey Necessary Real
open scoped Topology

def SquareRealization : Prop :=
  ∃ a : ℝ, 1 < a ∧ a < 18/5 ∧ ∀ L : Shift, L.Square a →
    ∀ φ : ℝ → ℝ, Window a L φ →
    ∃ T u₀ u₁ u f g d i, Outcome φ T u₀ u₁ u f g ∧ Bands a L.w T u d i

def IteratedRates (q : ℝ) (n : ℕ) (T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ σ : ℝ, 0 < σ → Comparable (𝓝[<] T) (fun t => log^[n+1] (Z σ u t))
    (fun t => (T-t) ^ (-1 / (q-1)))) ∧
  Comparable (𝓝[<] T) (fun t => log^[n+1] (M u t))
    (fun t => (T-t) ^ (-1 / (q-1))) ∧
  Comparable (𝓝[>] (0:ℝ)) (fun h => log^[n+1] (I T u h))
    (fun h => h ^ (-1 / (q-1)))

variable {a T q : ℝ} {S : Shift} {d : ℕ → ℝ} {i : ℝ → ℕ} {n : ℕ}
  {u₀ u₁ f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}

theorem Bands.unbounded (h : Bands a S.w T u d i) (ha : 1 < a) (hT : 0 < T) :
    Necessary.unbounded T u := by
  intro A
  exact (eventually_and.mpr ⟨show ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T from Ico_mem_nhdsLT hT,
    (h.mass_limit ha hT).eventually (eventually_gt_atTop A)⟩).exists

theorem SquareRealization.linear (H : SquareRealization) : Realization := by
  obtain ⟨a,ha,hu,h⟩ := H
  exact ⟨a,ha,hu,fun L hL => h L (hL.square ha)⟩

theorem Bands.double_rates (h : Bands a S.w T u d i) (ha : 1 < a) (hq : 1 < q)
    (ho : Outcome (doubleWeight q) T u₀ u₁ u f g) {L : ℝ}
    (htail : ∃ c > 0, ∃ C > 0, ∀ m : ℕ,
      c * log (L+m)^(1-q) ≤ ∑' k : ℕ, S.w (m+k) ∧
      (∑' k : ℕ, S.w (m+k)) ≤ C * log (L+m)^(1-q)) :
    IteratedRates q 1 T u := by
  have hT := ho.breakdown.positive
  have hc := h.remaining hT
  have h₁ : Comparable (𝓝[<] T) (M u) (fun t => (a ^ i t) ^ (1:ℝ)) := by
    simpa only [Real.rpow_one] using h.mass ha hT
  have hm := double_moment_of_tail ha h.limit hq one_pos htail hc h₁
  obtain ⟨_,_,hr,_,hdata⟩ := ho.thresholds
  have hi := double_integral_rate ho.breakdown.smooth hT hr hdata.1.1
    (h.unbounded ha hT) hm
  refine ⟨fun σ hσ => ?_,hm,hi⟩
  exact double_moment_of_tail ha h.limit hq (mul_pos (by norm_num : (0:ℝ) < 4) hσ)
    htail hc (h.moment hT hσ)

theorem Bands.iter_rates (h : Bands a S.w T u d i) (ha : 1 < a) (hq : 1 < q)
    (ho : Outcome (iterWeight q n) T u₀ u₁ u f g) {L : ℝ}
    (htail : ∃ c > 0, ∃ C > 0, ∀ m : ℕ,
      c * (logFloor^[n] (L+m))^(1-q) ≤ ∑' k : ℕ, S.w (m+k) ∧
      (∑' k : ℕ, S.w (m+k)) ≤ C * (logFloor^[n] (L+m))^(1-q)) :
    IteratedRates q n T u := by
  have hT := ho.breakdown.positive
  have hc := h.remaining hT
  have h₁ : Comparable (𝓝[<] T) (M u) (fun t => (a ^ i t) ^ (1:ℝ)) := by
    simpa only [Real.rpow_one] using h.mass ha hT
  have hm := iter_moment_of_tail ha h.limit hq one_pos htail hc h₁
  obtain ⟨_,_,hr,_,hdata⟩ := ho.thresholds
  have hi := iter_integral_rate ho.breakdown.smooth hT hr hdata.1.1
    (h.unbounded ha hT) hm
  refine ⟨fun σ hσ => ?_,hm,hi⟩
  exact iter_moment_of_tail ha h.limit hq (mul_pos (by norm_num : (0:ℝ) < 4) hσ)
    htail hc (h.moment hT hσ)


theorem SquareRealization.double (H : SquareRealization) (hq : 1 < q) :
    ∃ T u₀ u₁ u f g, Outcome (doubleWeight q) T u₀ u₁ u f g ∧
      IteratedRates q 1 T u := by
  obtain ⟨a,ha,_,h⟩ := H
  obtain ⟨S,hs,hw,L,_,ht⟩ := double_schedule_square_exists hq a ha
  obtain ⟨T,u₀,u₁,u,f,g,d,i,ho,hb⟩ := h S hs _ hw
  exact ⟨T,u₀,u₁,u,f,g,ho,hb.double_rates ha hq ho ht⟩

theorem SquareRealization.iter (n : ℕ) (H : SquareRealization) (hq : 1 < q) :
    ∃ T u₀ u₁ u f g, Outcome (iterWeight q n) T u₀ u₁ u f g ∧
      IteratedRates q n T u := by
  obtain ⟨a,ha,_,h⟩ := H
  obtain ⟨S,hs,hw,L,_,ht⟩ := iter_schedule_square_exists hq n a ha
  obtain ⟨T,u₀,u₁,u,f,g,d,i,ho,hb⟩ := h S hs _ hw
  exact ⟨T,u₀,u₁,u,f,g,ho,hb.iter_rates ha hq ho ht⟩

theorem Realization.double (H : Realization) (hq : 2 < q) :
    ∃ T u₀ u₁ u f g, Outcome (doubleWeight q) T u₀ u₁ u f g ∧
      IteratedRates q 1 T u := by
  obtain ⟨a,ha,_,h⟩ := H
  obtain ⟨S,hs,hw,L,_,ht⟩ := double_schedule_exists hq a ha
  obtain ⟨T,u₀,u₁,u,f,g,d,i,ho,hb⟩ := h S hs _ hw
  exact ⟨T,u₀,u₁,u,f,g,ho,hb.double_rates ha (by linarith) ho ht⟩

#print axioms Realization.double
#print axioms SquareRealization.double
#print axioms SquareRealization.iter

end Kirchhoff.Sharp
