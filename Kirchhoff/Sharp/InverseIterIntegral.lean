module

public import Kirchhoff.Sharp.InverseIterNecessary

@[expose] public section

/-!
# The primitive on an iterated-logarithmic scale

The mean value theorem compares the integral to the square of the
mass at one earlier time. On a large tail, taking any fixed positive
number of logarithms absorbs this square and its fixed prefactor.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {X : Flow} {d : ℕ} {T r q C p : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

private theorem slope_point (hv : X.Valid T) {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t < T) :
    ∃ v ∈ Ioo s t, X.F t - X.F s = X.M v ^ 2 * (t-s) := by
  have hD (z : ℝ) (hz : z ∈ Icc s t) : HasDerivAt X.F (X.M2 z) z :=
    (hv.F_deriv ⟨hs.le.trans hz.1, hz.2.trans_lt ht⟩).hasDerivAt (Ici_mem_nhds (hs.trans_le hz.1))
  obtain ⟨v, hv₀, hv₁⟩ := exists_hasDerivAt_eq_slope X.F X.M2 hst
    (fun z hz => (hD z hz).continuousAt.continuousWithinAt)
    (fun z hz => hD z (Ioo_subset_Icc_self hz))
  have hvt : v ∈ Ico 0 T := ⟨(hs.trans hv₀.1).le, hv₀.2.trans ht⟩
  rw [eq_div_iff (sub_pos.mpr hst).ne'] at hv₁
  exact ⟨v,hv₀,by rw [hv.sq hvt, hv₁]⟩

private theorem slope_bound {x y v A t : ℝ} (hA : 1 ≤ A) (hv : 0 ≤ v) (ht : 0 < t) (htT : t ≤ T)
    (h : y-x = v ^ 2 * t) (hy : x + A^2 * T < y) :
    A < v ∧ y ≤ (|x| + T) * v ^ 2 := by
  have h₁ : A < v := by
    by_contra! hle
    have he := mul_le_mul (pow_le_pow_left₀ hv hle 2) htT ht.le (sq_nonneg _)
    linarith only [h, hy, he]
  have hx : x ≤ |x| * v^2 :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (hA.trans h₁.le)))
  have h₂ := mul_le_mul_of_nonneg_left htT (sq_nonneg v)
  exact ⟨h₁, by linarith only [h, hx, h₂]⟩

theorem iter_integral_upper (hv : X.Valid T) (hp : p < 0) (hC : 0 < C)
    (hM : ∀ᶠ t in 𝓝[<] T, log^[d+1] (X.M t) ≤ C * (T-t) ^ p)
    (hI : Tendsto (fun h => X.F (T-h)) (𝓝[>] (0:ℝ)) atTop) :
    ∃ D > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), log^[d+1] (X.F (T-h)) ≤ D * h^p := by
  obtain ⟨b, hb, hb'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hM
  obtain ⟨s, hs₀, hs₁⟩ := exists_between (max_lt hb hv.positive)
  obtain ⟨hsb, hs⟩ := max_lt_iff.mp hs₀
  let B := |X.F s| + T
  have hB : 0 < B := add_pos_of_nonneg_of_pos (abs_nonneg _) hv.positive
  have hG : Comparable atTop (fun x : ℝ => B*x^(2:ℝ)) (fun x => x^(2:ℝ)) :=
    ⟨B, hB, B, hB, Eventually.of_forall fun _ => ⟨le_rfl,le_rfl⟩⟩
  obtain ⟨_, _, K, hK, hlate⟩ := hG.iterated_log tendsto_id (by norm_num) d
  obtain ⟨a,ha⟩ := eventually_atTop.mp hlate
  refine ⟨K*C, by positivity, ?_⟩
  filter_upwards [hI.eventually (eventually_gt_atTop (tower (d+1))),
    Ioo_mem_nhdsGT (sub_pos.mpr hs₁),
    hI.eventually (eventually_gt_atTop (X.F s + (max 1 a)^2*T))] with h hi hh hbig
  have htt : s < T-h := by linarith only [hh.2]
  have ht := sub_lt_self T hh.1
  obtain ⟨v,hv₀,hv₁⟩ := slope_point hv hs htt ht
  obtain ⟨h₁,h₂⟩ := slope_bound (le_max_left 1 a) (show 0 ≤ X.M v from sqrt_nonneg _)
    (sub_pos.mpr htt) (by linarith only [ht, hs] : T-h-s ≤ T) hv₁ hbig
  have hupper := (ha (X.M v) ((le_max_right 1 a).trans h₁.le)).2
  simp only [Real.rpow_two] at hupper
  have hm₀ : log^[d+1] (X.M v) ≤ C * h ^ p :=
    (hb' (show v ∈ Ioo b T from ⟨hsb.trans hv₀.1, hv₀.2.trans ht⟩)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hh.1
        (by linarith only [hv₀.2] : h ≤ T-v) hp.le) hC.le)
  rw [mul_assoc]
  exact (iter_log_mono hi h₂).trans (hupper.trans (mul_le_mul_of_nonneg_left hm₀ hK.le))

theorem iter_integral_rate (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hr : 0 < r) (hw : Data (iterWeight q d) r u₀ u₁) (hb : unbounded T u)
    (hM : Comparable (𝓝[<] T) (fun t => log^[d+1] (M u t))
      (fun t => (T-t) ^ (-1 / (q-1)))) :
    Comparable (𝓝[>] (0:ℝ)) (fun h => log^[d+1] (I T u h)) (fun h => h ^ (-1 / (q-1))) := by
  obtain ⟨hq, ⟨m, hm, hi⟩, _⟩ := iter_necessary hu hT hr hw hb
  obtain ⟨_, _, C, hC, he⟩ := hM
  have hp : -1 / (q-1) < 0 := div_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr hq)
  obtain ⟨x₀,hx,hm'⟩ := iterWeight_mono q d
  have ht := (geometric_clock hu hT hr hw hb (iterWeight_pos hx q d) hm'
    (by norm_num : (1:ℝ) < 2)).1
  obtain ⟨D,hD,hup⟩ := iter_integral_upper (d := d) (valid hu hT) hp hC
    (he.mono fun _ ht => ht.2) ht
  exact ⟨m,hm,D,hD,(hi.mono fun _ ht => ht.2).and hup⟩

#print axioms iter_integral_upper
#print axioms iter_integral_rate

end Kirchhoff.Sharp
