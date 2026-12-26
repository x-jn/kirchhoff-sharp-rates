module

public import Kirchhoff.Sharp.NecessaryRecovery
public import Kirchhoff.Sharp.IntegralPeak

@[expose] public section

/-!
# Initial Fourier costs on every large scale

An upper bound on the accumulated mass bounds the initial cost of
some mode above each sufficiently large cutoff. The statement uses
a free scale multiplier and the actual missing energy at the trace.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {T γ b A K C D z : ℝ} {p q : ℕ → ℝ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

theorem rate_covers_tail {P : ℝ → Prop} (hγ : γ < 1) (hA : 0 < A)
    (hs : ∀ᶠ h in 𝓝[>] (0:ℝ), P (A * rate γ b h)) :
    ∀ᶠ x in atTop, P x := by
  obtain ⟨a,ha,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hs.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1))))
  let R := fun y => A * rate γ b y
  have ht : Tendsto R (𝓝[>] 0) atTop := (rate_tendsto hγ b).const_mul_atTop hA
  have hb := half_pos ha
  filter_upwards [eventually_ge_atTop (R (a/2))] with x hx
  obtain ⟨d,hd,hx'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hb)).and
    (ht.eventually (eventually_ge_atTop x))).exists
  have hr (y : ℝ) (hy : y ∈ Icc d (a/2)) : y ∈ Ioo 0 a :=
    ⟨hd.1.trans_le hy.1,hy.2.trans_lt (half_lt_self ha)⟩
  have hc : ContinuousOn R (Icc d (a/2)) := by
    unfold R
    rw [← rate_profile_eq hγ b]
    intro y hy
    have hv := (h (hr y hy)).2
    exact ((profileTime_deriv hv.1 hv.2).continuousAt.const_mul A).continuousWithinAt
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc' hd.2.le hc
    (show x ∈ Icc (R (a/2)) (R d) from ⟨hx,hx'⟩)
  exact he ▸ (h (hr y hy)).1

theorem DefectBudget.mode_cost (hD : DefectBudget (Flow.physical T u) T D)
    (hpos : 0 < D) (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hb : unbounded T u) (hγ : 0 < γ) (hγ' : γ < 1)
    (hi : ∀ᶠ y in 𝓝[>] (0:ℝ), I T u y ≤ C * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) y)
    (hA : 0 < A) (hz : 0 < z) (hz' : z < 2)
    (hK : C + D*A^2 < z*K*A^2 * (A^(γ-1)*(1/(1-γ):ℝ)^b)) :
    ∀ᶠ x in atTop, ∃ n, x ≤ freq n ∧ 0 < inputEnergy u₀ u₁ n ∧
      freq n * max 1 (-log (inputEnergy u₀ u₁ n)) < K*x*weight γ b x := by
  have hr := hD.recover_mode hpos hu hT hb hz hz'
  have hc := (cutoff_ratio hγ hγ' b (z*K) hA).eventually_const_lt hK
  apply rate_covers_tail (b := b) hγ' hA
  filter_upwards [hr,hc,hi,Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1),
    (rate_tendsto hγ' b).eventually (eventually_gt_atTop 0)] with y hr' hc' hi' hy hy'
  obtain ⟨n,hn,hp,hn'⟩ := hr' _ (mul_pos hA hy')
  refine ⟨n,hn,hp,(mul_lt_mul_iff_of_pos_left hz).mp (hn'.trans_le ?_)⟩
  have hh := (lt_div_iff₀ (profileTime_pos _ _ hy.1 hy.2)).mp hc'
  rw [profileTime_rate_sq hγ' b hy.1 hy.2] at hi' hh
  linarith only [hi',hh]

/-- The initial cost estimate retains the exact deficit. -/
theorem TracePair.mode_cost (h : TracePair T u p q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hb : unbounded T u) (hγ : 0 < γ) (hγ' : γ < 1)
    (hi : ∀ᶠ y in 𝓝[>] (0:ℝ), I T u y ≤ C * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) y)
    (hA : 0 < A) (hK : 0 < K)
    (hB : C + energyDefect u p q*A^2 < 2*K*A^2 * (A^(γ-1)*(1/(1-γ):ℝ)^b)) :
    ∀ᶠ x in atTop, ∃ n, x ≤ freq n ∧ 0 < inputEnergy u₀ u₁ n ∧
      freq n * max 1 (-log (inputEnergy u₀ u₁ n)) < K*x*weight γ b x := by
  let L := K*A^2 * (A^(γ-1)*(1/(1-γ):ℝ)^b)
  have h₀ := sub_pos.mpr hγ'
  have hL : 0 < L := by unfold L; positivity
  have hd : energyDefect u p q < (2*L-C)/A^2 := by
    rw [lt_div_iff₀ (sq_pos_of_pos hA)]
    unfold L
    linarith only [hB]
  obtain ⟨D,hD,hD'⟩ := exists_between hd
  have h₁ : (C + D*A^2)/L < 2 := by
    rw [div_lt_iff₀ hL]
    linarith only [(lt_div_iff₀ (sq_pos_of_pos hA)).mp hD']
  obtain ⟨z,hz,hz'⟩ := exists_between (max_lt (by norm_num : (0:ℝ) < 2) h₁)
  obtain ⟨hz₀,hz₁⟩ := max_lt_iff.mp hz
  apply (h.budget hu hT hD).mode_cost (h.defect_nonneg.trans_lt hD) hu hT hb hγ hγ'
    hi hA hz₀ hz'
  exact ((div_lt_iff₀ hL).mp hz₁).trans_eq (by unfold L; ring)

#print axioms DefectBudget.mode_cost
#print axioms TracePair.mode_cost

end Kirchhoff.Sharp
