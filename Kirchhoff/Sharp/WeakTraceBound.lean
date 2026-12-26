module

public import Kirchhoff.Sharp.WeakTraceCutODE
public import Kirchhoff.Sharp.WeakTraceReciprocal

@[expose] public section

/-!
# A regular terminal vector of full energy rules out blow-up

A bound for the finite charges at the endpoint gives a bound for every
retained mode on a common time interval. Grönwall comparison from a
single smooth time then bounds the second moment up to the endpoint.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Escape Necessary
open scoped Topology

namespace Truncation

variable {X : Flow} {T s t B : ℝ}

/-- Uniform control of the charges suffices to propagate every mode with a
frequency independent constant on the final interval. -/
theorem mode_growth (h : X.Valid T) (hs : Compatible X T) (h₀ : s ∈ Ico 0 T)
    (hB : 0 < B) (hb : ∀ r ∈ Ico s T, ∀ N, U X N r ≤ B)
    (ht : t ∈ Ico s T) (n : ℕ) :
    X.e n t ≤ (X.C * exp (B*T)) * X.e n s := by
  let N := n+1
  have hn : n ∈ Finset.range N := Finset.mem_range.mpr (Nat.lt_succ_self _)
  have hsub : Icc s t ⊆ Ico 0 T := fun _ hr => ⟨h₀.1.trans hr.1, hr.2.trans_lt ht.2⟩
  have hc : ContinuousOn (mode X N n) (Icc s t) := fun r hr =>
    (mode_deriv h (hsub hr) N n).continuousWithinAt.mono
      (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr h₀.1))
  have hd (r : ℝ) (hr : r ∈ Ico s t) :
      HasDerivWithinAt (mode X N n) (modeSlope X N n r) (Ici r) r :=
    (mode_deriv h (hsub (Ico_subset_Icc_self hr)) N n).mono (Ici_subset_Ici.mpr (h₀.1.trans hr.1))
  have he (r : ℝ) (hr : r ∈ Ico s t) :
      ‖modeSlope X N n r‖ ≤ B * ‖mode X N n r‖ + 0 := by
    have h₁ := hsub (Ico_subset_Icc_self hr)
    have h₂ : 0 ≤ mode X N n r := D_nonneg ..
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg h₂,add_zero]
    exact (modeSlope_le h hs h₁ hn).trans
      (mul_le_mul_of_nonneg_right (hb _ ⟨hr.1,h₁.2⟩ N) h₂)
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le hc hd (le_refl _) he t
    (right_mem_Icc.mpr ht.1)
  have h₁ : 0 ≤ mode X N n t := D_nonneg ..
  have h₂ : 0 ≤ mode X N n s := D_nonneg ..
  rw [gronwallBound_ε0,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg h₁,abs_of_nonneg h₂] at hg
  have htime : t-s ≤ T := by linarith only [h₀.1,ht.2]
  have hscale := exp_le_exp.mpr (mul_le_mul_of_nonneg_left htime hB.le)
  have hm := mul_le_mul (mode_bounds h hs h₀ N n).2 hscale (exp_pos _).le
    (mul_nonneg (zero_le_one.trans h.C_ge) (X.e_nonneg n s))
  rw [mul_right_comm] at hm
  exact ((mode_bounds h hs (hsub (right_mem_Icc.mpr ht.1)) N n).1.trans hg).trans hm

theorem bounded_of_cost (h : X.Valid T) (hs : Compatible X T) (h₀ : s ∈ Ico 0 T)
    (hB : 0 < B) (hb : ∀ r ∈ Ico s T, ∀ N, U X N r ≤ B) : ¬ X.Unbounded T := by
  let L := X.C * exp (B*T)
  have hhead := h.M_cont.mono (show Icc 0 s ⊆ Ico 0 T from fun _ hr =>
    ⟨hr.1,hr.2.trans_lt h₀.2⟩)
  obtain ⟨A,hA⟩ := isCompact_Icc.bddAbove_image hhead
  intro hun
  obtain ⟨t,ht,hM⟩ := hun (max A √(L*X.M2 s))
  rcases le_total t s with hl | hl
  · exact hM.not_ge ((hA ⟨t,⟨ht.1,hl⟩,rfl⟩).trans (le_max_left ..))
  have hh : X.M2 t ≤ L*X.M2 s := by
    refine hasSum_le (fun n => ?_) (h.mass t ht) ((h.mass s h₀).mul_left L)
    rw [mul_left_comm L]
    exact mul_le_mul_of_nonneg_left (mode_growth h hs h₀ hB hb ⟨hl,ht.2⟩ n) (sq_nonneg _)
  exact hM.not_ge ((sqrt_le_sqrt hh).trans (le_max_right ..))

end Truncation

open Truncation

variable {T : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ} {p q : ℕ → ℝ}

theorem TracePair.bounded_of_full_critical (h : TracePair T u p q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (he : phaseEnergy 1 p q = doubledEnergy u 0) (hc : Critical p q) :
    ¬ unbounded T u := by
  let X := Flow.physical T u
  let K := (2+X.E) * ∑' n, freq n * (p n^2 + q n^2)
  let B := 2*(1+K)
  let s := max 0 (T - 1/B)
  have hv : X.Valid T := valid hu hT
  have hs : Compatible X T := strain_hasSum hu
  have hk (N : ℕ) : cost N X.E p q ≤ K := cost_bound h.psum h.qsum he hc N
  have hl (N : ℕ) : Tendsto (U X N) (𝓝[<] T) (𝓝 (cost N X.E p q)) :=
    cost_tendsto (fun n => (h.coord n).1) (fun n => (h.coord n).2) X.E N
  have hK : 0 ≤ K := by
    apply le_trans _ (hk 1)
    refine ge_of_tendsto (hl 1) ?_
    filter_upwards [Ico_mem_nhdsLT hT] with t ht
    exact U_nonneg hv hs ht 1
  have hB : 0 < B := by unfold B; positivity
  have h₀ : s ∈ Ico 0 T := ⟨le_max_left ..,max_lt hT (sub_lt_self _ (by positivity))⟩
  apply bounded_of_cost hv hs h₀ hB
  intro t ht N
  have hdist : T-t ≤ 1/B := sub_le_comm.mp ((le_max_right ..).trans ht.1)
  exact backward_bound (fun _ hr => U_nonneg hv hs hr N) (fun _ hr => U_deriv hv hr N)
    (fun _ hr => costSlope_le hv hs hr N) (hl N) (hk N) ⟨h₀.1.trans ht.1,ht.2⟩ hdist

/-- No regularity of the initial spectrum beyond smoothness is required. -/
theorem TracePair.defect_of_critical (h : TracePair T u p q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hb : unbounded T u) (hc : Critical p q) :
    phaseEnergy 1 p q < doubledEnergy u 0 :=
  h.bound.lt_of_ne fun he => h.bounded_of_full_critical hu hT he hc hb

end Kirchhoff.Sharp

#print axioms Kirchhoff.Sharp.Truncation.mode_growth
#print axioms Kirchhoff.Sharp.TracePair.bounded_of_full_critical
#print axioms Kirchhoff.Sharp.TracePair.defect_of_critical
