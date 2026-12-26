module

public import Kirchhoff.Sharp.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Two-sided estimates and power-logarithmic profiles

Multiplicative comparisons use positive constants and eventual inequalities.
Real powers may have either sign. A logarithmic perturbation of an inverse
power contributes a lower-order term after taking one logarithm.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Filter Set
open scoped Topology

variable {α δ : Type*} {l : Filter α} {f g u v : α → ℝ}

namespace Comparable

theorem refl (f : α → ℝ) : Comparable l f f :=
  ⟨1, one_pos, 1, one_pos, Eventually.of_forall fun _ => by simp⟩

theorem symm (h : Comparable l f g) : Comparable l g f := by
  obtain ⟨m, hm, M, hM, h⟩ := h
  refine ⟨M⁻¹, by positivity, m⁻¹, by positivity, ?_⟩
  filter_upwards [h] with t ht
  exact ⟨(inv_mul_le_iff₀ hM).mpr ht.2, (le_inv_mul_iff₀ hm).mpr ht.1⟩

theorem trans (h : Comparable l f g) (k : Comparable l g u) : Comparable l f u := by
  obtain ⟨m, hm, M, hM, h⟩ := h
  obtain ⟨n, hn, N, hN, k⟩ := k
  refine ⟨m*n, by positivity, M*N, by positivity, ?_⟩
  filter_upwards [h, k] with t ht kt
  rw [mul_assoc, mul_assoc]
  exact ⟨(mul_le_mul_of_nonneg_left kt.1 hm.le).trans ht.1,
    ht.2.trans (mul_le_mul_of_nonneg_left kt.2 hM.le)⟩

theorem congr (h : Comparable l f g) (hf : f =ᶠ[l] u) (hg : g =ᶠ[l] v) :
    Comparable l u v := by
  obtain ⟨m, hm, M, hM, h⟩ := h
  refine ⟨m, hm, M, hM, ?_⟩
  filter_upwards [h, hf, hg] with t ht h₁ h₂
  rwa [← h₁, ← h₂]

theorem comp (h : Comparable l f g) {k : Filter δ} {y : δ → α} (hy : Tendsto y k l) :
    Comparable k (fun t => f (y t)) (fun t => g (y t)) := by
  obtain ⟨m, hm, M, hM, h⟩ := h
  exact ⟨m, hm, M, hM, hy.eventually h⟩

theorem pos (h : Comparable l f g) (hg : ∀ᶠ t in l, 0 < g t) : ∀ᶠ t in l, 0 < f t := by
  obtain ⟨m, hm, _, _, h⟩ := h
  filter_upwards [h, hg] with t ht hgt
  exact (mul_pos hm hgt).trans_le ht.1

theorem mul (h : Comparable l f g) (k : Comparable l u v)
    (hg : ∀ᶠ t in l, 0 ≤ g t) (hv : ∀ᶠ t in l, 0 ≤ v t) :
    Comparable l (fun t => f t * u t) (fun t => g t * v t) := by
  obtain ⟨m, hm, M, hM, h⟩ := h
  obtain ⟨n, hn, N, hN, k⟩ := k
  refine ⟨m*n, by positivity, M*N, by positivity, ?_⟩
  filter_upwards [h, k, hg, hv] with t ht kt hgt hvt
  rw [mul_mul_mul_comm m, mul_mul_mul_comm M]
  have hf := (mul_nonneg hm.le hgt).trans ht.1
  have hu := (mul_nonneg hn.le hvt).trans kt.1
  exact ⟨mul_le_mul ht.1 kt.1 (mul_nonneg hn.le hvt) hf,
    mul_le_mul ht.2 kt.2 hu (mul_nonneg hM.le hgt)⟩

/-- Taking negative powers reverses the two constants. -/
theorem rpow (h : Comparable l f g) (hg : ∀ᶠ t in l, 0 < g t) (p : ℝ) :
    Comparable l (fun t => f t ^ p) (fun t => g t ^ p) := by
  obtain ⟨m, hm, M, hM, h⟩ := h
  rcases le_total 0 p with hp | hp
  · refine ⟨m^p, by positivity, M^p, by positivity, ?_⟩
    filter_upwards [h, hg] with t ht hgt
    rw [← Real.mul_rpow hm.le hgt.le, ← Real.mul_rpow hM.le hgt.le]
    have h₀ := mul_nonneg hm.le hgt.le
    exact ⟨Real.rpow_le_rpow h₀ ht.1 hp, Real.rpow_le_rpow (h₀.trans ht.1) ht.2 hp⟩
  · refine ⟨M^p, by positivity, m^p, by positivity, ?_⟩
    filter_upwards [h, hg] with t ht hgt
    rw [← Real.mul_rpow hM.le hgt.le, ← Real.mul_rpow hm.le hgt.le]
    have h₀ := mul_pos hm hgt
    exact ⟨Real.rpow_le_rpow_of_nonpos (h₀.trans_le ht.1) ht.2 hp,
      Real.rpow_le_rpow_of_nonpos h₀ ht.1 hp⟩

theorem of_tendsto_div {a : ℝ} (ha : 0 < a) (hg : ∀ᶠ t in l, 0 < g t)
    (h : Tendsto (fun t => f t / g t) l (𝓝 a)) : Comparable l f g := by
  refine ⟨a/2, by positivity, 2*a, by positivity, ?_⟩
  filter_upwards [hg, h.eventually_const_lt (half_lt_self ha),
    h.eventually_lt_const (show a < 2*a by linarith)] with t hgt hl hu
  exact ⟨((lt_div_iff₀ hgt).mp hl).le, ((div_lt_iff₀ hgt).mp hu).le⟩

end Comparable

/-- The coefficient in the logarithm is insensitive to the sign of the
log correction and to a fixed positive time scale. -/
theorem power_log_ratio (hf : Tendsto f l atTop) {a : ℝ} (ha : 0 < a) (p q : ℝ) :
    Tendsto (fun t => log (a * (f t ^ p * log (f t) ^ q)) / log (f t)) l (𝓝 p) := by
  have hL : Tendsto (fun t => log (f t)) l atTop := Real.tendsto_log_atTop.comp hf
  have ho : Tendsto (fun t => log (log (f t)) / log (f t)) l (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL
  have h := ((hL.const_div_atTop (log a)).add_const p).add (ho.const_mul q)
  rw [zero_add, mul_zero, add_zero] at h
  apply h.congr'
  filter_upwards [hf.eventually (eventually_gt_atTop 0),
    hL.eventually (eventually_gt_atTop 0)] with t ht hlt
  rw [Real.log_mul ha.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow ht, Real.log_rpow hlt]
  field_simp
  ring

theorem log_inv_tendsto : Tendsto (fun h : ℝ => log (1/h)) (𝓝[>] 0) atTop := by
  simp only [one_div]
  exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero

theorem profile_log_ratio {a : ℝ} (ha : 0 < a) (p q : ℝ) :
    Tendsto (fun h : ℝ => log (a * (h ^ (-p) * (log (1/h)) ^ q)) / log (1/h))
      (𝓝[>] 0) (𝓝 p) := by
  have hI : Tendsto (fun h : ℝ => 1/h) (𝓝[>] 0) atTop := by
    simp only [one_div]
    exact tendsto_inv_nhdsGT_zero
  apply (power_log_ratio hI ha p q).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hp : 0 < h := hh
  rw [one_div, Real.inv_rpow hp.le, Real.rpow_neg hp.le]

theorem profile_tendsto {p : ℝ} (hp : 0 < p) (q : ℝ) :
    Tendsto (fun h : ℝ => h ^ (-p) * (log (1/h)) ^ q) (𝓝[>] 0) atTop := by
  have hL := (profile_log_ratio one_pos p q).pos_mul_atTop hp log_inv_tendsto
  apply (Real.tendsto_exp_atTop.comp hL).congr'
  filter_upwards [self_mem_nhdsWithin, log_inv_tendsto.eventually (eventually_gt_atTop 0)]
    with h hh hl
  have hh' : 0 < h := hh
  simp only [Function.comp_apply, one_mul, div_mul_cancel₀ _ hl.ne']
  exact Real.exp_log (by positivity)

theorem rate_log_ratio {γ a : ℝ} (hγ : γ < 1) (ha : 0 < a) (b : ℝ) :
    Tendsto (fun h => log (a * rate γ b h) / log (1/h)) (𝓝[>] (0:ℝ)) (𝓝 (1/(1-γ))) := by
  have _ := sub_pos.mpr hγ
  simpa only [rate, neg_div] using profile_log_ratio ha (1/(1-γ)) (b/(1-γ))

theorem rate_tendsto {γ : ℝ} (hγ : γ < 1) (b : ℝ) :
    Tendsto (rate γ b) (𝓝[>] (0:ℝ)) atTop := by
  unfold rate
  simpa only [neg_div] using profile_tendsto (one_div_pos.mpr (sub_pos.mpr hγ)) (b/(1-γ))

#print axioms Comparable.rpow
#print axioms power_log_ratio
#print axioms profile_tendsto
#print axioms rate_tendsto

end Kirchhoff.Sharp
