module

public import Kirchhoff.Sharp.NecessaryWeight
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

/-!
# Passage times through the integral levels of an arbitrary weight

We first work with the increasing quantity |b(0)| + F. Consecutive
levels are separated by a fixed fraction of the spectral cost N φ(N).
The mean value theorem, applied before the upper level has been
exceeded, bounds the time required to pass from one level to the next.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary Finset
open scoped Topology

variable {X : Flow} {T t D N r a : ℝ} {φ : ℝ → ℝ}

private theorem level_passage (h : X.Valid T) (hf : Tendsto X.F (𝓝[<] T) atTop)
    (ht : t ∈ Ico 0 T) (hD : |X.b 0| + X.F t < D) :
    ∃ u ∈ Ico 0 T, t < u ∧ |X.b 0| + X.F u = D ∧
      ∃ v ∈ Ioo t u, X.F u - X.F t = (u - t) * X.M2 v := by
  obtain ⟨w, hw, hw'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT ht.2)).and
    (hf.eventually (eventually_gt_atTop (D - |X.b 0|)))).exists
  have hc : ContinuousOn X.F (Icc t w) := by
    intro v hv
    exact ((h.F_deriv ⟨ht.1.trans hv.1, hv.2.trans_lt hw.2⟩).mono
      (show Icc t w ⊆ Ici 0 from fun _ hz => ht.1.trans hz.1)).continuousWithinAt
  obtain ⟨u,hu,hu'⟩ := intermediate_value_Ioo hw.1.le hc
    (show D - |X.b 0| ∈ Ioo (X.F t) (X.F w) from ⟨by linarith only [hD], hw'⟩)
  have htu : u < T := hu.2.trans hw.2
  obtain ⟨v,hv,hv'⟩ := exists_hasDerivAt_eq_slope X.F X.M2 hu.1
    (hc.mono (Icc_subset_Icc_right hu.2.le))
    (fun z hz => (h.F_deriv ⟨ht.1.trans hz.1.le, hz.2.trans htu⟩).hasDerivAt
      (Ici_mem_nhds (ht.1.trans_lt hz.1)))
  refine ⟨u, ⟨ht.1.trans hu.1.le, htu⟩, hu.1, by linarith only [hu'], v, hv, ?_⟩
  rw [hv', mul_div_cancel₀ _ (sub_pos.mpr hu.1).ne']

private theorem passage_step (h : X.Valid T) (hf : Tendsto X.F (𝓝[<] T) atTop)
    (hE : 0 < X.E) (hr : 0 < r) (ha : 1 < a) (hN : 0 < N)
    (hp : 0 < φ N) (hm : φ N ≤ φ (a*N))
    (hs : ∀ v ∈ Ico 0 T, |X.b 0| + X.F v ≤ r * N * φ N →
      X.M2 v ≤ (X.E+1)*N^2)
    (ht : t ∈ Ico 0 T) (hl : |X.b 0| + X.F t ≤ r/a * N * φ N) :
    ∃ u ∈ Ico 0 T, (1 - 1/a)*r/(X.E+1) * (φ N/N) ≤ u-t ∧
      |X.b 0| + X.F u ≤ r/a * (a*N) * φ (a*N) := by
  have ha₀ := zero_lt_one.trans ha
  have hl' : |X.b 0| + X.F t < r * N * φ N :=
    hl.trans_lt (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (div_lt_self hr ha) hN) hp)
  obtain ⟨u,hu,htu,he,v,hv,hv'⟩ := level_passage h hf ht hl'
  have hvt : v ∈ Ico 0 T := ⟨ht.1.trans hv.1.le, hv.2.trans hu.2⟩
  have hv₂ := hs _ hvt ((add_le_add_right (h.F_mono hvt hu hv.2.le) _).trans_eq he)
  refine ⟨u,hu,?_,?_⟩
  · apply (mul_le_mul_iff_of_pos_right (show 0 < (X.E+1)*N^2 by positivity)).mp
    calc
      _ = r*N*φ N - r/a*N*φ N := by field_simp
      _ ≤ X.F u - X.F t := by linarith only [hl, he]
      _ = (u-t) * X.M2 v := hv'
      _ ≤ _ := mul_le_mul_of_nonneg_left hv₂ (sub_pos.mpr htu).le
  · rw [he, ← mul_assoc, div_mul_cancel₀ r ha₀.ne']
    exact mul_le_mul_of_nonneg_left hm (by positivity)

/-- All finite geometric sums are controlled by the remaining time, with
the same constant at every truncation. -/
private theorem finite_passage (h : X.Valid T) (hu : X.Unbounded T) (hr : 0 < r)
    (ha : 1 < a) (hN : 0 < N) (hp : 0 < φ N) (hm : MonotoneOn φ (Ici N))
    (hs : ∀ x ≥ N, ∀ v ∈ Ico 0 T, |X.b 0| + X.F v ≤ r * x * φ x →
      X.M2 v ≤ (X.E+1)*x^2)
    (ht : t ∈ Ico 0 T) (hl : |X.b 0| + X.F t ≤ r/a * N * φ N) (m : ℕ) :
    (1 - 1/a)*r/(X.E+1) * (∑ j ∈ range m, φ (a^j*N)/(a^j*N)) ≤ T-t := by
  let c := (1 - 1/a)*r/(X.E+1)
  have hi (k : ℕ) :
      ∃ u ∈ Ico 0 T, c * (∑ j ∈ range k, φ (a^j*N)/(a^j*N)) ≤ u-t ∧
        |X.b 0| + X.F u ≤ r/a * (a^k*N) * φ (a^k*N) := by
    induction k with
    | zero => exact ⟨t,ht,by simp,by simpa using hl⟩
    | succ k ih =>
      obtain ⟨u,hu',hτ,hl'⟩ := ih
      have h₁ : N ≤ a^k*N := le_mul_of_one_le_left hN.le (one_le_pow₀ ha.le)
      have h₂ := hN.trans_le h₁
      have h₃ := le_mul_of_one_le_left h₂.le ha.le
      have h₄ := hp.trans_le (hm le_rfl h₁ h₁)
      obtain ⟨v,hv,hv',hl''⟩ :=
        passage_step h (cumulative_diverges h hu) (h.E_pos hu) hr ha h₂ h₄
          (hm h₁ (h₁.trans h₃) h₃) (hs _ h₁) hu' hl'
      refine ⟨v,hv,?_,?_⟩
      · rw [sum_range_succ, mul_add]
        exact (add_le_add hτ hv').trans_eq (by ring)
      · rw [pow_succ', mul_assoc a]
        exact hl''
  obtain ⟨u,hu',hτ,_⟩ := hi m
  exact hτ.trans (by linarith only [hu'.2])

/-- Passing from finite to infinite tails also proves convergence of
the discrete clock. No convergence hypothesis enters the proof. -/
theorem tail_passage (h : X.Valid T) (hu : X.Unbounded T) (hr : 0 < r)
    (ha : 1 < a) (hN : 0 < N) (hp : 0 < φ N) (hm : MonotoneOn φ (Ici N))
    (hs : ∀ x ≥ N, ∀ v ∈ Ico 0 T, |X.b 0| + X.F v ≤ r * x * φ x →
      X.M2 v ≤ (X.E+1)*x^2)
    (ht : t ∈ Ico 0 T) (hl : |X.b 0| + X.F t ≤ r/a * N * φ N) :
    Summable (fun j : ℕ => φ (a^j*N)/(a^j*N)) ∧
    (1 - 1/a)*r/(X.E+1) * (∑' j : ℕ, φ (a^j*N)/(a^j*N)) ≤ T-t := by
  have hE := h.E_pos hu
  have ha₀ := zero_lt_one.trans ha
  have h₁ := sub_pos.mpr (div_lt_self zero_lt_one ha)
  have hc : 0 < (1 - 1/a)*r/(X.E+1) := by positivity
  have hn (j : ℕ) : 0 ≤ φ (a^j*N)/(a^j*N) := by
    have h₀ : N ≤ a^j*N := le_mul_of_one_le_left hN.le (one_le_pow₀ ha.le)
    exact div_nonneg (hp.le.trans (hm le_rfl h₀ h₀)) (hN.le.trans h₀)
  have hs' (m : ℕ) : (∑ j ∈ range m, φ (a^j*N)/(a^j*N)) ≤
      (T-t) / ((1 - 1/a)*r/(X.E+1)) := by
    rw [le_div_iff₀ hc, mul_comm]
    exact finite_passage h hu hr ha hN hp hm hs ht hl m
  refine ⟨summable_of_sum_range_le hn hs', ?_⟩
  rw [mul_comm, ← le_div_iff₀ hc]
  exact Real.tsum_le_of_sum_range_le hn hs'

#print axioms tail_passage

end Kirchhoff.Sharp
