module

public import Kirchhoff.Sharp.AsymptoticSmooth
public import Kirchhoff.Sharp.NecessaryContinuous

@[expose] public section

/-!
# A continuous clock for arbitrary admissible initial spectral weights

The exponential series is tested on the positive integer spectrum.
Smoothness of the physical solution supplies every polynomial moment
through the equation and the endpoint conditions. This allows the
factor four in the clock even for weights without a logarithmic lower
bound. No regularity of the weight between frequencies is needed for
the cost-envelope version.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter MeasureTheory Necessary
open scoped Topology

variable {X : Flow} {T t d r z x₀ : ℝ} {φ G : ℝ → ℝ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

/-- Splitting according to the size of the weight itself gives any
strict exponential coefficient using one higher polynomial moment. -/
theorem ModalData.spend_moment (hw : ModalData X φ r) (hd : 0 < d) (hd' : d < 2*r)
    (hm : Summable (fun n => freq n ^ (2 + d * (2/(2*r-d))) * X.e n 0)) :
    TailData X φ d := by
  unfold ModalData at hw
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (X.e_nonneg ..))
    (fun n => ?_) (hw.add hm)
  change freq n ^ 2 * exp (d * φ (freq n)) * X.e n 0 ≤
    exp (2*r*φ (freq n)) * X.e n 0 + freq n ^ (2 + d * (2/(2*r-d))) * X.e n 0
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (X.e_nonneg ..)
  have hx := freq_pos n
  rcases le_total (2 * log (freq n)) ((2*r-d)*φ (freq n)) with hl|hl
  · apply le_trans _ (le_add_of_nonneg_right (by positivity))
    rw [← log_le_iff_le_exp (by positivity), log_mul (by positivity) (by positivity),
      log_pow, log_exp]
    push_cast
    linarith only [hl]
  · apply le_trans _ (le_add_of_nonneg_left (exp_pos _).le)
    rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow, log_exp, log_rpow hx]
    push_cast
    have h₁ : φ (freq n) ≤ 2/(2*r-d) * log (freq n) := by
      rw [div_mul_eq_mul_div, le_div_iff₀' (sub_pos.mpr hd')]
      exact hl
    linarith only [mul_le_mul_of_nonneg_left h₁ hd.le]

/-- General monotone cost theorem. The weight φ itself may be
nonmonotone. The comparisons with G are needed only on the integer
spectrum, and only above sufficiently large real cutoffs. -/
theorem continuous_cost (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hw : Data φ r u₀ u₁) (hb : unbounded T u)
    (hg : Tendsto G atTop atTop) (hm : MonotoneOn G (Ici x₀))
    (hG : ∀ᶠ N in atTop, ∀ n, N ≤ freq n → G N ≤ freq n * φ (freq n))
    (hz : 0 < z) (hz' : z < 4*r) :
    ∃ a > 0, ∀ᶠ N in atTop, IntegrableOn (fun v => G v / v^3) (Ioi N) ∧
      ∀ h ∈ Ioo 0 a, I T u h ≤ z * G N →
        2*z * (∫ v in Ioi N, G v / v^3) ≤ doubledEnergy u 0 * h + I T u h/N^2 := by
  obtain ⟨d,hd,hd'⟩ := exists_between (show z/2 < 2*r by linarith only [hz'])
  have ht := (hw.modal hu).spend_moment ((half_pos hz).trans hd) hd'
    (smooth_moment hu ⟨le_rfl,hT⟩ _)
  exact continuous_cost_tail (valid hu hT) hb ht hg hm hG hz (by linarith only [hd])

/-- Continuous lower clock for every eventually positive and monotone
spectral weight. In particular, the tail integral in the conclusion
must be finite. -/
theorem continuous_clock (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hw : Data φ r u₀ u₁) (hb : unbounded T u)
    (hp : 0 < φ x₀) (hm : MonotoneOn φ (Ici x₀)) (hz : 0 < z) (hz' : z < 4*r) :
    ∃ a > 0, ∀ᶠ N in atTop, IntegrableOn (fun v => φ v / v^2) (Ioi N) ∧
      ∀ h ∈ Ioo 0 a, I T u h ≤ z * N * φ N →
        2*z * (∫ v in Ioi N, φ v / v^2) ≤ doubledEnergy u 0 * h + I T u h/N^2 := by
  let G := fun x => x * φ x
  have hg : Tendsto G atTop atTop := by
    apply tendsto_atTop_mono' _ _ (tendsto_id.atTop_mul_const hp)
    filter_upwards [eventually_ge_atTop x₀,eventually_ge_atTop 0] with x hx hx'
    exact mul_le_mul_of_nonneg_left (hm le_rfl hx hx) hx'
  have hm' : MonotoneOn G (Ici (max x₀ 0)) := by
    intro x hx y hy hxy
    obtain ⟨hx₀,hx⟩ := max_le_iff.mp hx
    exact mul_le_mul hxy (hm hx₀ (hx₀.trans hxy) hxy)
      (hp.le.trans (hm le_rfl hx₀ hx₀)) (hx.trans hxy)
  have hG : ∀ᶠ N in atTop, ∀ n, N ≤ freq n → G N ≤ freq n * φ (freq n) := by
    filter_upwards [eventually_ge_atTop (max x₀ 0)] with N hN n hn
    exact hm' hN (hN.trans hn) hn
  obtain ⟨a,ha,hs⟩ := continuous_cost hu hT hw hb hg hm' hG hz hz'
  refine ⟨a,ha,?_⟩
  filter_upwards [hs,eventually_gt_atTop 0] with N hN h₀
  have he : EqOn (fun v => G v / v^3) (fun v => φ v / v^2) (Ioi N) := by
    intro x hx
    have hx' : 0 < x := h₀.trans hx
    change x * φ x / x^3 = φ x / x^2
    field_simp
  refine ⟨hN.1.congr_fun he measurableSet_Ioi,?_⟩
  intro y hy hl
  rw [← setIntegral_congr_fun measurableSet_Ioi he]
  rw [mul_assoc z] at hl
  exact hN.2 y hy hl

#print axioms ModalData.spend_moment
#print axioms continuous_cost
#print axioms continuous_clock

end Kirchhoff.Sharp
