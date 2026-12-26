module

public import Kirchhoff.Sharp.NecessaryRectangles
public import Kirchhoff.Sharp.NecessaryWeight

@[expose] public section

/-!
# The cumulative moment as a clock for arbitrary monotone costs

A geometric partition lets us charge the increase of F from one
spectral level to the next against the actual time spent. Keeping the
lower level in each difference recovers the subtracted boundary term
in the continuous clock, without invoking a differentiable inverse.
-/

noncomputable section
namespace Kirchhoff.Sharp.ClockIntegral

open Real Set Filter MeasureTheory Necessary
open scoped Topology

variable {X : Flow} {T t x N z a D E : ℝ} {G : ℝ → ℝ}

private theorem hit (h : X.Valid T) (hf : Tendsto X.F (𝓝[<] T) atTop)
    (ht : t ∈ Ico 0 T) (hx : 0 < x) (hd : X.F t ≤ D)
    (hs : X.F t < D → ∀ v ∈ Ico t T, X.F v ≤ D → X.M2 v ≤ E*x^2) :
    ∃ u ∈ Ico t T, X.F u = D ∧ D/x^2 ≤ E*(u-t) + X.F t/x^2 := by
  rcases hd.eq_or_lt with hd₀|hd₀
  · exact ⟨t,⟨le_rfl,ht.2⟩,hd₀,by simp [hd₀]⟩
  obtain ⟨w, hw, hw'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT ht.2)).and
    (hf.eventually (eventually_ge_atTop D))).exists
  have hc : ContinuousOn X.F (Icc t w) := by
    intro v hv
    exact ((h.F_deriv ⟨ht.1.trans hv.1, hv.2.trans_lt hw.2⟩).mono
      (show Icc t w ⊆ Ici 0 from fun _ hz => ht.1.trans hz.1)).continuousWithinAt
  obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc hw.1.le hc
    (show D ∈ Icc (X.F t) (X.F w) from ⟨hd, hw'⟩)
  have htu : u < T := hu.2.trans_lt hw.2
  refine ⟨u,⟨hu.1,htu⟩,hu',?_⟩
  rcases hu.1.eq_or_lt with he|he
  · simp [he,hu']
  obtain ⟨v,hv,hv'⟩ := exists_hasDerivAt_eq_slope X.F X.M2 he
    (hc.mono (Icc_subset_Icc_right hu.2))
    (fun s hs => (h.F_deriv ⟨ht.1.trans hs.1.le, hs.2.trans htu⟩).hasDerivAt
      (Ici_mem_nhds (ht.1.trans_lt hs.1)))
  have hv₂ := hs hd₀ v ⟨hv.1.le,hv.2.trans htu⟩ ((h.F_mono
    ⟨ht.1.trans hv.1.le,hv.2.trans htu⟩ ⟨ht.1.trans he.le,htu⟩ hv.2.le).trans_eq hu')
  rw [hv',hu',div_le_iff₀ (sub_pos.mpr he)] at hv₂
  field_simp
  linarith only [hv₂]

private theorem grid (h : X.Valid T) (hf : Tendsto X.F (𝓝[<] T) atTop)
    (ht : t ∈ Ico 0 T) (hz : 0 < z) (hN : 0 < N)
    (hp : 0 ≤ G N) (hm : MonotoneOn G (Ici N)) (hd : X.F t ≤ z*G N)
    (hs : ∀ x ≥ N, X.F t < z*G x → ∀ v ∈ Ico t T, X.F v ≤ z*G x → X.M2 v ≤ E*x^2)
    (ha : 1 < a) (m : ℕ) :
    ∃ u ∈ Ico t T, X.F u = z * G (a^m*N) ∧
      factor a * z * (∫ v in N..a^m*N, G v / v^3) + z*G (a^m*N)/(a*(a^m*N))^2 ≤
        E*(u-t) + X.F t/N^2 := by
  have ha' := zero_lt_one.trans ha
  induction m with
  | zero =>
    obtain ⟨u,hu,he,hf'⟩ := hit h hf ht hN hd (hs N le_rfl)
    simp only [pow_zero, one_mul, intervalIntegral.integral_same, mul_zero, zero_add]
    refine ⟨u,hu,he,le_trans ?_ hf'⟩
    apply div_le_div_of_nonneg_left (mul_nonneg hz.le hp) (sq_pos_of_pos hN)
    exact pow_le_pow_left₀ hN.le (le_mul_of_one_le_left hN.le ha.le) 2
  | succ m ih =>
    obtain ⟨u,hu,he,hprev⟩ := ih
    let x := a^m*N
    have hx : N ≤ x := le_mul_of_one_le_left hN.le (one_le_pow₀ ha.le)
    have hx' := hN.trans_le hx
    have hy := le_mul_of_one_le_left hx'.le ha.le
    have hu' : u ∈ Ico 0 T := ⟨ht.1.trans hu.1,hu.2⟩
    have hu₁ : X.F u ≤ z*G (a*x) :=
      he.le.trans (mul_le_mul_of_nonneg_left (hm hx (hx.trans hy) hy) hz.le)
    obtain ⟨w,hw,hw',hstep⟩ := hit h hf hu' (hx'.trans_le hy) hu₁
      (E := E) (fun huF v hv => hs _ (hx.trans hy)
        ((h.F_mono ht hu' hu.1).trans_lt huF) v ⟨hu.1.trans hv.1,hv.2⟩)
    rw [pow_succ', mul_assoc a]
    refine ⟨w,⟨hu.1.trans hw.1,hw.2⟩,hw',?_⟩
    rw [he] at hstep
    rw [← intervalIntegral.integral_add_adjacent_intervals (integrable hN hm le_rfl hx)
      (integrable hN hm hx hy)]
    have hrect := mul_le_mul_of_nonneg_left (rectangle hN hp hm hx ha) hz.le
    unfold x at hrect hstep
    simp only [div_eq_mul_inv] at hrect hstep hprev ⊢
    linarith only [hrect,hstep,hprev]

/-- The exact lower bound for the remaining time at a fixed cutoff,
using a uniform differential bound on all larger levels. -/
theorem bound (h : X.Valid T) (hu : X.Unbounded T) (ht : t ∈ Ico 0 T)
    (hE : 0 < E) (hz : 0 < z) (hN : 0 < N)
    (hp : 0 ≤ G N) (hm : MonotoneOn G (Ici N)) (hd : X.F t ≤ z*G N)
    (hs : ∀ x ≥ N, X.F t < z*G x → ∀ v ∈ Ico t T, X.F v ≤ z*G x → X.M2 v ≤ E*x^2) :
    IntegrableOn (fun v => G v / v^3) (Ioi N) ∧
      2 * z * (∫ v in Ioi N, G v / v^3) ≤ E*(T-t) + X.F t/N^2 := by
  apply exhaust hN hp hm hz
  intro a ha m
  obtain ⟨u,hu',_,hb⟩ := grid h (cumulative_diverges h hu) ht hz hN hp hm hd hs ha m
  have hx : N ≤ a^m*N := le_mul_of_one_le_left hN.le (one_le_pow₀ ha.le)
  have hn := hp.trans (hm le_rfl hx hx)
  apply (le_add_of_nonneg_right
    (div_nonneg (mul_nonneg hz.le hn) (sq_nonneg _))).trans (hb.trans ?_)
  exact add_le_add_left (mul_le_mul_of_nonneg_left (by linarith only [hu'.2]) hE.le) _

#print axioms bound

end Kirchhoff.Sharp.ClockIntegral
