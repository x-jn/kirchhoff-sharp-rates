module

public import Kirchhoff.Sharp.AsymptoticCost
public import Kirchhoff.Sharp.AsymptoticFrequency

@[expose] public section

/-!
# Instantaneous peaks at the sharp integral clock

A geometric grid is used to locate the peaks. Its ratio can be taken
arbitrarily close to one. No asymptotic regularity of the cost is needed.
A strict increase of the comparison sequence automatically excludes
plateaus, even for a discontinuous monotone cost.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter MeasureTheory Necessary
open scoped Topology

variable {x₀ x y T r c z A B a : ℝ} {G φ : ℝ → ℝ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ} {X : Flow}

private theorem cost_peak_step (hv : X.Valid T) (hm : MonotoneOn G (Ici x₀))
    (hx : 0 < x) (h : x₀ ≤ x) (hxy : x ≤ y)
    (hi : IntegrableOn (fun v => G v / v^3) (Ioi x))
    (hc : 0 < c) (hB : c * (A*a)^2 < B) (he : y = a*x)
    (hh : c * costTail G x < T) (hg : 0 < costTail G y)
    (hd : X.F (T-c*costTail G x) - B*G x < X.F (T-c*costTail G y) - B*G y) :
    ∃ v ∈ Ioo 0 T, c * costTail G y < v ∧ v < c * costTail G x ∧
      A*y < X.M (T-v) := by
  obtain ⟨hl,hu⟩ := costTail_difference hm hx h hxy hi
  have hxy' := sub_nonneg.mpr (hm h (h.trans hxy) hxy)
  have hle := sub_nonneg.mp ((div_nonneg hxy' (sq_nonneg y)).trans hl)
  have hB' := (mul_nonneg hc.le (sq_nonneg _)).trans hB.le
  have hlt : costTail G y < costTail G x := by
    apply hle.lt_of_ne
    intro heq
    rw [heq] at hd
    exact hd.not_ge (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (hm h (h.trans hxy) hxy) hB'))
  apply peak_of_increase hv (mul_pos hc hg) (mul_lt_mul_of_pos_left hlt hc) hh
  have h₂ := (le_div_iff₀ (pow_pos hx 2)).mp hu
  calc
    _ = c * (A*a)^2 * ((costTail G x - costTail G y)*x^2) := by rw [he]; ring
    _ ≤ c * (A*a)^2 * (G y - G x) :=
      mul_le_mul_of_nonneg_left h₂ (mul_nonneg hc.le (sq_nonneg _))
    _ ≤ B * (G y - G x) := mul_le_mul_of_nonneg_right hB.le hxy'
    _ < _ := by linarith only [hd]

theorem costTail_grid_peaks_of_estimates {P : ℝ} (hv : (Flow.physical T u).Valid T)
    (hg : Tendsto G atTop atTop) (hm : MonotoneOn G (Ici x₀)) (hP : 0 < P)
    (hest : ∀ z > 0, z < 4*r → CostEstimate G z P T u)
    (ha : 1 < a) (hc : 0 < c) (hE : c * P < 4*r)
    (hA : c * (A*a)^2 < 4*r) :
    ∃ᶠ n : ℕ in atTop, ∃ h ∈ Ioo 0 T, c * costTail G (a^(n+1)) < h ∧
      h < c * costTail G (a^n) ∧ A * a^(n+1) < M u (T-h) := by
  let X := Flow.physical T u
  have hT := hv.positive
  obtain ⟨z,hz,hz'⟩ := exists_between (max_lt hE hA)
  obtain ⟨hz₁,hz₂⟩ := max_lt_iff.mp hz
  obtain ⟨B,hB,hB'⟩ := exists_between hz₂
  have ht := tendsto_pow_atTop_atTop_of_one_lt ha
  have hh := ht.eventually (costTail_barrier_of_estimate hT hg hm hP hc hz₁
    (hest _ ((mul_pos hc hP).trans hz₁) hz'))
  let D (n : ℕ) := X.F (T-c*costTail G (a^n)) - B*G (a^n)
  have hD : Tendsto D atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ ((hg.comp ht).const_mul_atTop (sub_pos.mpr hB'))
    filter_upwards [hh] with n hn
    have hl : z * G (a^n) < X.F (T-c*costTail G (a^n)) :=
      hn.2.2.2 _ ⟨mul_pos hc hn.2.1, le_rfl⟩
    change (z-B)*G (a^n) ≤ D n
    unfold D
    linarith only [hl]
  have hh' := (tendsto_add_atTop_nat 1).eventually hh
  refine ((increasing_steps hD).and_eventually
    (hh.and (hh'.and (ht.eventually (eventually_ge_atTop x₀))))).mono ?_
  rintro n ⟨hd,hn,hn',hx⟩
  exact cost_peak_step hv hm (pow_pos (zero_lt_one.trans ha) n) hx
    (pow_le_pow_right₀ ha.le (Nat.le_succ n)) hn.1 hc hB (pow_succ' a n)
    hn.2.2.1 hn'.2.1 hd

theorem costTail_peaks_of_estimates {P : ℝ} (hv : (Flow.physical T u).Valid T)
    (hg : Tendsto G atTop atTop) (hm : MonotoneOn G (Ici x₀)) (hP : 0 < P)
    (hest : ∀ z > 0, z < 4*r → CostEstimate G z P T u)
    (hc : 0 < c) (hE : c * P < 4*r)
    (hA : 0 < A) (hA' : c * A^2 < 4*r) (L : ℝ) :
    ∃ᶠ h in 𝓝[>] (0:ℝ), h < T ∧ L < M u (T-h)/A ∧
      IntegrableOn (fun v => G v / v^3) (Ioi (M u (T-h)/A)) ∧
      0 < costTail G (M u (T-h)/A) ∧ c * costTail G (M u (T-h)/A) < h := by
  have hh := (one_lt_div (by positivity : 0 < c*A^2)).mpr hA'
  have hh' : 1 < √(4*r/(c*A^2)) := (Real.lt_sqrt zero_le_one).mpr (by rwa [one_pow])
  obtain ⟨a,ha,ha'⟩ := exists_between hh'
  have ha₀ := zero_lt_one.trans ha
  have hA₀ : c * (A*a)^2 < 4*r := by
    have he := (lt_div_iff₀ (by positivity : 0 < c*A^2)).mp ((Real.lt_sqrt ha₀.le).mp ha')
    rw [mul_pow]
    linarith only [he]
  have hf := costTail_grid_peaks_of_estimates hv hg hm hP hest ha hc hE hA₀
  obtain ⟨z,hz,hz'⟩ := exists_between hE
  have hi := (costTail_barrier_of_estimate hv.positive hg hm hP hc hz
    (hest _ ((mul_pos hc hP).trans hz) hz')).mono fun _ hn => hn.1
  have ht := tendsto_pow_atTop_atTop_of_one_lt ha
  have hl := (costTail_tendsto hg hm hi).comp ht
  have ht' := ht.comp (tendsto_add_atTop_nat 1)
  have hτ := hl.const_mul c
  rw [mul_zero] at hτ
  rw [frequently_iff_forall_eventually_exists_and]
  intro P hP
  obtain ⟨ε,hε,hε'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hP
  obtain ⟨n,⟨h,hh,h₁,h₂,h₃⟩,hin,hx,hL,hsmall⟩ :=
    (hf.and_eventually ((ht'.eventually hi).and
      ((ht'.eventually (eventually_ge_atTop x₀)).and
      ((ht'.eventually (eventually_ge_atTop L)).and (hτ.eventually_lt_const hε))))).exists
  have hM := (lt_div_iff₀' hA).mpr h₃
  have hp := pow_pos ha₀ (n+1)
  have hj := hin.mono_set (Ioi_subset_Ioi hM.le)
  have hmono := sub_nonneg.mp ((div_nonneg
    (sub_nonneg.mpr (hm hx (hx.trans hM.le) hM.le)) (sq_nonneg _)).trans
    (costTail_difference hm hp hx hM.le hin).1)
  exact ⟨h, ⟨hh.2,hL.trans_lt hM,hj,costTail_pos hg hm (hp.trans hM) (hx.trans hM.le) hj,
    (mul_le_mul_of_nonneg_left hmono hc.le).trans_lt h₁⟩, hε' ⟨hh.1,h₂.trans hsmall⟩⟩

/-- The ratio between successive frequencies may be taken as close to
one as desired. Increasing steps occur infinitely often. -/
theorem costTail_grid_peaks (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hw : Data φ r u₀ u₁) (hb : unbounded T u)
    (hg : Tendsto G atTop atTop) (hm : MonotoneOn G (Ici x₀))
    (hG : ∀ᶠ N in atTop, ∀ n, N ≤ freq n → G N ≤ freq n * φ (freq n))
    (ha : 1 < a) (hc : 0 < c) (hE : c * doubledEnergy u 0 < 4*r)
    (hA : c * (A*a)^2 < 4*r) :
    ∃ᶠ n : ℕ in atTop, ∃ h ∈ Ioo 0 T, c * costTail G (a^(n+1)) < h ∧
      h < c * costTail G (a^n) ∧ A * a^(n+1) < M u (T-h) :=
  costTail_grid_peaks_of_estimates (valid hu hT) hg hm ((valid hu hT).E_pos hb)
    (fun _ hz hz' => continuous_cost hu hT hw hb hg hm hG hz hz') ha hc hE hA

/-- The frequency argument in the lower bound is the instantaneous
norm divided by A. With A equal to the square root of the doubled
energy, the full coefficient four times the radius divided by that
energy can be approached. -/
theorem costTail_peaks (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hw : Data φ r u₀ u₁) (hb : unbounded T u)
    (hg : Tendsto G atTop atTop) (hm : MonotoneOn G (Ici x₀))
    (hG : ∀ᶠ N in atTop, ∀ n, N ≤ freq n → G N ≤ freq n * φ (freq n))
    (hc : 0 < c) (hE : c * doubledEnergy u 0 < 4*r)
    (hA : 0 < A) (hA' : c * A^2 < 4*r) (L : ℝ) :
    ∃ᶠ h in 𝓝[>] (0:ℝ), h < T ∧ L < M u (T-h)/A ∧
      IntegrableOn (fun v => G v / v^3) (Ioi (M u (T-h)/A)) ∧
      0 < costTail G (M u (T-h)/A) ∧ c * costTail G (M u (T-h)/A) < h :=
  costTail_peaks_of_estimates (valid hu hT) hg hm ((valid hu hT).E_pos hb)
    (fun _ hz hz' => continuous_cost hu hT hw hb hg hm hG hz hz') hc hE hA hA' L

#print axioms costTail_grid_peaks
#print axioms costTail_peaks

end Kirchhoff.Sharp
