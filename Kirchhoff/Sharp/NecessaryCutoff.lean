module

public import Kirchhoff.Sharp.NecessaryClock
public import Kirchhoff.Sharp.AsymptoticModal

@[expose] public section

/-!
# Recovering the factor four in the integral threshold

The first frequency split at an arbitrarily small multiple of the
accumulated mass shows that the endpoint term is negligible. The
second uses both endpoint terms and spends any strict fraction of
the initial radius. This argument applies to all eventually increasing
weights growing faster than the logarithm.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {X : Flow} {T t d r c x₀ : ℝ} {φ : ℝ → ℝ}

theorem ModalData.spend (hw : ModalData X φ r) (hd : d < 2*r)
    (hφ : ∀ C : ℝ, ∀ᶠ x in atTop, C * log x ≤ φ x) :
    TailData X φ d := by
  have hf : Tendsto freq atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ => show (n : ℝ) ≤ freq n from
      le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hf.eventually (hφ (2 / (2*r-d))))
  unfold ModalData at hw
  unfold TailData
  apply (summable_nat_add_iff N).mp
  apply Summable.of_nonneg_of_le
    (fun _ => mul_nonneg (by positivity) (X.e_nonneg ..)) _
    ((summable_nat_add_iff N).mpr hw)
  intro n
  apply mul_le_mul_of_nonneg_right _ (X.e_nonneg ..)
  have hh := hN (n+N) (Nat.le_add_left ..)
  rw [div_mul_eq_mul_div, div_le_iff₀ (sub_pos.mpr hd)] at hh
  have hx := freq_pos (n+N)
  rw [← log_le_iff_le_exp (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_exp]
  push_cast
  linarith only [hh]

/-- G may be any lower bound for the frequency times the weight on
all higher integer modes. In particular it can be a monotone envelope. -/
theorem cutoff_cost {G : ℝ → ℝ} (h : X.Valid T) (hu : X.Unbounded T)
    (hs : TailData X φ d) (hc : 0 < c) (hc' : c < 2*d)
    (hG : ∀ᶠ N in atTop, ∀ n, N ≤ freq n → G N ≤ freq n * φ (freq n)) :
    ∃ B : ℝ, ∃ a > 0, ∀ᶠ N in atTop, ∀ y ∈ Ioo 0 a,
      X.F (T-y) ≤ c * G N → X.M2 (T-y) ≤ X.E * N^2 + B := by
  have hd₀ : 0 < d := by linarith only [hc,hc']
  have hq : ∀ᶠ t in 𝓝[<] T, (|X.b 0| + |X.b t| + X.F t) / 2 ≤ d/c * X.F t := by
    have hlim := (modal_ratio h hu).eventually_lt_const
      (show 1/2 < d/c from (lt_div_iff₀ hc).mpr (by linarith only [hc']))
    filter_upwards [hlim,(cumulative_diverges h hu).eventually (eventually_gt_atTop 0)]
      with t ht hF
    exact ((div_lt_iff₀ hF).mp ht).le
  have hh := Flow.remaining_eventually (T := T)
    (P := fun _ t => t ∈ Ico 0 T ∧ (|X.b 0| + |X.b t| + X.F t) / 2 ≤ d/c * X.F t)
    ((eventually_mem_set.mpr (Ico_mem_nhdsLT h.positive)).and hq)
  obtain ⟨a,ha,ha'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hh
  obtain ⟨B,_,hB⟩ := real_split h hs
  refine ⟨B,a,ha,?_⟩
  filter_upwards [hG] with N hN
  intro y hy hl
  let t := T-y
  have ht : t ∈ Ico 0 T := (ha' hy).1
  have hL : (|X.b 0| + |X.b t| + X.F t) / 2 ≤ d * G N := by
    exact ((ha' hy).2.trans (mul_le_mul_of_nonneg_left hl (div_pos hd₀ hc).le)).trans_eq
      (by field_simp)
  apply hB ((|X.b 0| + |X.b t| + X.F t) / 2) t N ht
  · intro n hn
    rw [mul_assoc d]
    exact hL.trans (mul_le_mul_of_nonneg_left (hN n hn) hd₀.le)
  · intro n
    rw [div_div]
    exact h.sharp_bound n ht

/-- A single additive remainder works for all large real cutoffs and
all sufficiently late times. The threshold may approach four times
the initial radius from below. -/
theorem sharp_cutoff (h : X.Valid T) (hu : X.Unbounded T) (hw : ModalData X φ r)
    (hφ : ∀ C : ℝ, ∀ᶠ x in atTop, C * log x ≤ φ x)
    (hp : 0 < φ x₀) (hm : MonotoneOn φ (Ici x₀))
    (hc : 0 < c) (hc' : c < 4*r) :
    ∃ B : ℝ, ∃ a > 0, ∀ᶠ N in atTop, ∀ y ∈ Ioo 0 a,
      X.F (T-y) ≤ c * N * φ N → X.M2 (T-y) ≤ X.E * N^2 + B := by
  obtain ⟨d,hd,hd'⟩ := exists_between (show c/2 < 2*r by linarith only [hc'])
  have hG : ∀ᶠ N in atTop, ∀ n, N ≤ freq n → N * φ N ≤ freq n * φ (freq n) := by
    filter_upwards [eventually_ge_atTop x₀] with N hN n hn
    exact mul_le_mul hn (hm hN (hN.trans hn) hn)
      (hp.le.trans (hm le_rfl hN hN)) (freq_pos n).le
  simpa only [mul_assoc c] using
    cutoff_cost (G := fun N => N * φ N) h hu (hw.spend hd' hφ) hc
      (by linarith only [hd]) hG

#print axioms cutoff_cost
#print axioms ModalData.spend
#print axioms sharp_cutoff

end Kirchhoff.Sharp
