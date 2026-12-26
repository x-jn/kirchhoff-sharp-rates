module

public import Kirchhoff.Sharp.AsymptoticCritical
public import Kirchhoff.Sharp.NecessaryDefectSplit
public import Kirchhoff.Sharp.WeakTraceLoss
public import Kirchhoff.Sharp.Bands

@[expose] public section

/-!
# Full supercritical divergence for every singular smooth solution

A positive defect gives the conclusion even at subcritical orders
by the terminal energy barrier. With zero defect the energy outside
a fixed finite set is uniformly small near the terminal time. The
critical lower bound then forces large moments at every higher order.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary Escape
open scoped Topology

variable {X : Flow} {T t d D A σ : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

theorem split_frequency (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) {p : ℝ} (h : X.Valid T) (hD : TailEnergyBound X T D)
    (hA : 0 < A) (hp : 1 < p) :
    ∃ L : ℝ, ∀ᶠ t in 𝓝[<] T, ∀ d U V : ℝ, 0 < d →
      HasSum (fun n => w n * X.e n t) U →
      HasSum (fun n => w n ^ p * X.e n t) V →
      A^(p-1)*(d*U) ≤ A^(p-1)*(A*D+d*L) + d^p*V := by
  obtain ⟨F,hF⟩ := hD
  obtain ⟨R,hR⟩ := (F.finite_toSet.image w).bddAbove
  let B := max R 0
  have hB : 0 ≤ B := le_max_right ..
  refine ⟨B*X.E,?_⟩
  filter_upwards [hF,Ico_mem_nhdsLT h.positive] with t hFt ht d U V hd hu hv
  let e₀ (n : ℕ) := if n ∈ F then X.e n t else 0
  have hs : HasSum e₀ (∑ n ∈ F, X.e n t) := by
    rw [show (∑ n ∈ F, X.e n t) = ∑ n ∈ F, e₀ n from
      Finset.sum_congr rfl (fun _ hn => (ite_eq_left hn).symm)]
    exact hasSum_sum_of_ne_finset_zero fun _ hn => ite_eq_right hn
  let W := A^(p-1)
  have hW : 0 ≤ W := (Real.rpow_pos_of_pos hA _).le
  have he := h.energy t ht
  have h₁ := (hu.mul_left d).mul_left W
  have h₂ := ((((he.sub hs).mul_left A).add
    ((he.mul_left B).mul_left d)).mul_left W).add (hv.mul_left (d^p))
  refine le_trans (hasSum_le ?_ h₁ h₂) ?_
  · intro n
    change W * (d * (w n * X.e n t)) ≤
      W * (A * (X.e n t - e₀ n) + d * (B * X.e n t)) +
      d^p * (w n^p * X.e n t)
    have hn := hw n
    have he₀ := X.e_nonneg n t
    have hlow : 0 ≤ d*(B * X.e n t) := by positivity
    have hhigh : 0 ≤ d^p * (w n^p * X.e n t) := by positivity
    by_cases hf : n ∈ F
    · have hf' : w n ≤ B := (show w n ≤ R from hR (mem_image_of_mem _ hf)).trans
        (le_max_left ..)
      rw [show e₀ n = X.e n t from ite_eq_left hf,sub_self,mul_zero,zero_add]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hf' he₀) hd.le) hW).trans (le_add_of_nonneg_right hhigh)
    rw [show e₀ n = 0 from ite_eq_right hf,sub_zero]
    rcases le_total (d * w n) A with hsmall|hlarge
    · rw [← mul_assoc d (w n)]
      exact (mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hsmall he₀).trans (le_add_of_nonneg_right hlow))
        hW).trans (le_add_of_nonneg_right hhigh)
    have hW' : W ≤ (d * w n)^(p-1) :=
      Real.rpow_le_rpow hA.le hlarge (sub_nonneg.mpr hp.le)
    have hx := mul_le_mul_of_nonneg_right hW' (mul_nonneg (mul_pos hd hn).le he₀)
    rw [← mul_assoc ((d * w n)^(p-1)), ← Real.rpow_add_one (mul_pos hd hn).ne', sub_add_cancel,
      Real.mul_rpow hd.le hn.le] at hx
    refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hW (add_nonneg
      (mul_nonneg hA.le he₀) hlow)))
    linarith only [hx]
  · refine add_le_add ?_ le_rfl
    apply mul_le_mul_of_nonneg_left _ hW
    exact add_le_add (mul_le_mul_of_nonneg_left hFt hA.le)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (sub_le_self X.E (by positivity : 0 ≤ (X.c t - 1)^2 / 2)) hB) hd.le)

private theorem supercritical_of_small_tail (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hb : unbounded T u) (hσ : 1/4 < σ)
    (htail : ∀ D > 0, TailEnergyBound (Flow.physical T u) T D) :
    Tendsto (fun d => d^(4*σ) * Z σ u (T-d)) (𝓝[>] (0:ℝ)) atTop := by
  let X := Flow.physical T u
  let S := √X.C
  have hv : X.Valid T := valid hu hT
  have hS : 0 < S := Real.sqrt_pos.mpr (zero_lt_one.trans_le hv.C_ge)
  have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id'.mpr nhdsWithin_le_nhds
  have hsub : Tendsto (fun y => T-y) (𝓝[>] (0:ℝ)) (𝓝[<] T) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [sub_zero] using hid.const_sub T
    · filter_upwards [self_mem_nhdsWithin] with y hy using sub_lt_self T hy
  refine tendsto_atTop.mpr fun R => ?_
  have hg := tendsto_rpow_atTop (show 0 < 4*σ-1 by linarith only [hσ])
  obtain ⟨A,hA,hR⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hg.eventually (eventually_ge_atTop (S*R)))).exists
  let D := 1/(2*S*A)
  have hD : 0 < D := by unfold D; positivity
  have hD' : S*(A*D) = 1/2 := by unfold D; field_simp
  obtain ⟨L,hL⟩ := split_frequency freq freq_pos hv (htail D hD) hA
    (show 1 < 4*σ by linarith only [hσ])
  have hc := (hid.mul_const L).const_mul S
  rw [zero_mul,mul_zero] at hc
  filter_upwards [self_mem_nhdsWithin,hsub.eventually hL,
    hsub.eventually (show ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T from Ico_mem_nhdsLT hT),
    hc.eventually_le_const (by norm_num : (0:ℝ) < 1/2)] with d hd hcut ht hsmall
  have hd' : 0 < d := hd
  have hlo : 2 ≤ S*((T-(T-d))*Z (1/4) u (T-d)) := by
    rw [← mul_assoc]
    exact (critical_lifespan hu hT hb).2 _ ht
  rw [sub_sub_cancel] at hlo
  have hup := hcut d _ _ hd' (critical_sum hu ht) (smooth_Z_sum hu ht σ)
  have haux : 1 ≤ S*(d*Z (1/4) u (T-d))-S*(A*D+d*L) := by
    linarith only [hlo,hD',hsmall]
  have haux' := mul_le_mul_of_nonneg_left haux (Real.rpow_pos_of_pos hA (4*σ-1)).le
  apply (mul_le_mul_iff_of_pos_left hS).mp
  linarith only [hR,haux',mul_le_mul_of_nonneg_left hup hS.le]

/-- Divergence beyond the reciprocal time scale at every order
strictly above the local well-posedness threshold. -/
theorem universal_supercritical (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hb : unbounded T u) (hσ : 1/4 < σ) :
    Tendsto (fun d => d^(4*σ) * Z σ u (T-d)) (𝓝[>] (0:ℝ)) atTop := by
  obtain ⟨p,q,h⟩ := trace_pair hu hT
  rcases lt_or_eq_of_le h.bound with hdef|hzero
  · exact (h.superlinear hu hT hdef).2 _ (by linarith only [hσ])
  refine supercritical_of_small_tail hu hT hb hσ fun D hD => ?_
  exact TailEnergyBound.of_trace hu hT h.coord h.psum h.qsum (by linarith only [hD,hzero])

/-- In particular h times the order-one mass diverges along the full
right neighbourhood of zero. -/
theorem universal_mass (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hb : unbounded T u) :
    Tendsto (fun d => d*M u (T-d)) (𝓝[>] (0:ℝ)) atTop := by
  have h := universal_supercritical hu hT hb (by norm_num : (1:ℝ)/4 < 1/2)
  rw [show (4:ℝ)*(1/2) = 2 by norm_num] at h
  apply (Real.tendsto_sqrt_atTop.comp h).congr'
  filter_upwards [self_mem_nhdsWithin] with d hd
  have hd' : 0 < d := hd
  rw [Function.comp_apply,Real.rpow_two,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hd'.le,
    sqrt_Z]

#print axioms universal_supercritical
#print axioms universal_mass

end Kirchhoff.Sharp
