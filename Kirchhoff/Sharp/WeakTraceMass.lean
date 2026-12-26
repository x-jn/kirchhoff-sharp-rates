module

public import Kirchhoff.Sharp.WeakTrace

@[expose] public section

/-!
# A quantitative lower bound for the escaping mass

Let S be the terminal strain and D the energy deficit. Any number m with
(1+S)m + m²/2 < D is a lower bound for the mass above each fixed cutoff,
eventually in time. The maximal energy for a given missing mass is obtained
by assigning that mass to the displacement.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Finset Escape
open scoped Topology

variable {T m E : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ} {p q : ℕ → ℝ}

/-- Positive root of the excess energy equation when E exceeds the
terminal energy. -/
def escapedMass (p q : ℕ → ℝ) (E : ℝ) : ℝ :=
  let a := 1 + ∑' n, p n ^ 2
  √(a^2 + 2*(E - phaseEnergy 1 p q)) - a

theorem lt_escapedMass_iff (hm : 0 ≤ m) :
    m < escapedMass p q E ↔
    (1 + ∑' n, p n^2) * m + m^2/2 < E - phaseEnergy 1 p q := by
  have hp : 0 ≤ ∑' n, p n^2 := tsum_nonneg fun _ => sq_nonneg _
  unfold escapedMass
  rw [lt_sub_iff_add_lt, Real.lt_sqrt (by positivity)]
  constructor <;> intro h <;> linarith only [h]

theorem escapedMass_pos (hg : phaseEnergy 1 p q < E) : 0 < escapedMass p q E := by
  rw [lt_escapedMass_iff le_rfl, mul_zero, zero_pow (by decide : 2 ≠ 0), zero_div, zero_add]
  exact sub_pos.mpr hg

private def augmented (m : ℝ) (p q : ℕ → ℝ) (F : Finset ℕ) :=
  (∑ n ∈ F, q n^2) + ((∑ n ∈ F, p n^2) + m) + ((∑ n ∈ F, p n^2) + m)^2 / 2

private theorem forced_packet (hp : Summable (fun n => p n^2))
    (hq : Summable (fun n => q n^2)) (F : Finset ℕ)
    (h : augmented m p q F < phaseEnergy 1 p q) :
    ∃ G : Finset ℕ, (∀ n ∈ G, n ∉ F) ∧ m ≤ ∑ n ∈ G, (p n^2 + q n^2) := by
  let e := fun n => p n^2 + q n^2
  have hp0 : 0 ≤ ∑' n, p n ^ 2 := tsum_nonneg fun _ => sq_nonneg _
  have hq₀ := hq.sum_le_tsum F (fun _ _ => sq_nonneg _)
  have htot : ∑ n ∈ F, e n + m < ∑' n, e n := by
    simp only [e, hp.tsum_add hq, sum_add_distrib]
    by_contra! hle
    have hs : ∑' n, p n^2 ≤ (∑ n ∈ F, p n^2) + m := by linarith only [hle,hq₀]
    have hs' := pow_le_pow_left₀ hp0 hs 2
    unfold augmented phaseEnergy at h
    linarith only [h,hle,hs']
  have hsum : Tendsto (fun G : Finset ℕ => ∑ n ∈ G, e n) atTop (𝓝 (∑' n, e n)) := (hp.add hq).hasSum
  obtain ⟨G,hG⟩ := (hsum.eventually_const_lt htot).exists
  refine ⟨G.filter (fun n => n ∉ F), fun _ hn => (mem_filter.mp hn).2, ?_⟩
  have hsmall : ∑ n ∈ G.filter (· ∈ F), e n ≤ ∑ n ∈ F, e n :=
    sum_le_sum_of_subset_of_nonneg (fun _ hn => (mem_filter.mp hn).2)
      (fun _ _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  change m ≤ ∑ n ∈ G.filter (fun n => n ∉ F), e n
  linarith only [hG,hsmall,sum_filter_add_sum_filter_not G (· ∈ F) e]

theorem TracePair.escapes_of_lt (h : TracePair T u p q) (hu : SmoothSolution u T u₀ u₁)
    (hT : 0 < T) (hm : 0 ≤ m) (hd : m < escapedMass p q (doubledEnergy u 0)) :
    Escapes (𝓝[<] T) (fun t n => freq n * coeff (u t) n)
      (fun t n => coeff (velocity u t) n) m := by
  intro R
  obtain ⟨N,hN⟩ := exists_nat_ge R
  let F := Finset.range N
  let x := fun t n => freq n * coeff (u t) n
  let v := fun t n => coeff (velocity u t) n
  have hsmall : augmented m p q F < doubledEnergy u 0 := by
    have hp := h.psum.sum_le_tsum F (fun _ _ => sq_nonneg _)
    have hq := h.qsum.sum_le_tsum F (fun _ _ => sq_nonneg _)
    have hp₂ := pow_le_pow_left₀ (add_nonneg (sum_nonneg (s := F) (fun i _ => sq_nonneg (p i))) hm)
      (add_le_add_left hp m) 2
    have hs := (lt_escapedMass_iff hm).mp hd
    unfold phaseEnergy at hs
    unfold augmented
    linarith only [hs,hp,hq,hp₂]
  have hp := (tendsto_finsetSum F fun n _ => (h.coord n).1.pow 2).add_const m
  have hq := tendsto_finsetSum F fun n _ => (h.coord n).2.pow 2
  have ha : Tendsto (fun t => augmented m (x t) (v t) F) (𝓝[<] T)
      (𝓝 (augmented m p q F)) := (hq.add hp).add ((hp.pow 2).div_const 2)
  filter_upwards [ha.eventually_lt_const hsmall, Ico_mem_nhdsLT hT] with t ht htime
  rw [← phase_eq hu t htime] at ht
  obtain ⟨hp',hq'⟩ := phase_sums hu t htime
  obtain ⟨G,hG,hG'⟩ := forced_packet hp' hq' F ht
  refine ⟨G,fun n hn => ?_,hG'⟩
  have hn' : N ≤ n := le_of_not_gt fun hlt => (hG n hn) (mem_range.mpr hlt)
  exact hN.trans ((Nat.cast_le.mpr hn').trans (le_add_of_nonneg_right zero_le_one))

end Kirchhoff.Sharp

#print axioms Kirchhoff.Sharp.lt_escapedMass_iff
#print axioms Kirchhoff.Sharp.TracePair.escapes_of_lt
