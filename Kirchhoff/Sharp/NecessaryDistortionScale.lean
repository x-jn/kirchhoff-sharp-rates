module

public import Kirchhoff.Sharp.NecessaryMeanDistortion
public import Kirchhoff.Sharp.NecessaryTransferRadius

@[expose] public section

/-!
# Mode transfer using the mean stiffness distortion

The initial segment uses the corrected oscillator logarithm.
The final segment uses the best constant comparison at its own
scale. The error in the exponent can be arbitrarily small.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {X : Flow} {T γ b A C L ω ν t : ℝ} {p q : ℕ → ℝ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

def meanLoss (ω γ b C A : ℝ) : ℝ :=
  (C/2 + ω*A^2) / (2*A^2 * (A^(γ-1)*(1/(1-γ):ℝ)^b))

theorem meanLoss_lt (hγ' : γ < 1) (hA : 0 < A) :
    meanLoss ω γ b C A < L ↔ C/2 + ω*A^2 < 2*L*A^2 * (A^(γ-1)*(1/(1-γ):ℝ)^b) := by
  have h₀ := sub_pos.mpr hγ'
  rw [meanLoss,div_lt_iff₀ (by positivity)]
  ring_nf

private theorem mean_scale {P : ℝ → Prop} (h : X.Valid T) (hb : X.Unbounded T)
    (hP : ∀ᶠ y in 𝓝[>] (0:ℝ), P y)
    (hγ : 0 < γ) (hγ' : γ < 1) (hA : 0 < A) (hC : 0 < C)
    (hi : ∀ᶠ y in 𝓝[>] (0:ℝ), X.F (T-y) ≤ C * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) y)
    (hL : C/2 + ν*A^2 < 2*L*A^2 * (A^(γ-1)*(1/(1-γ):ℝ)^b)) :
    ∀ᶠ x in atTop, ∃ y ∈ Ioo 0 T, P y ∧
      (|X.b 0| + |X.b (T-y)| + X.F (T-y))/(2*x) + ν*x*y ≤ 2*L*weight γ b x := by
  let B := 2*L*A^2 * (A^(γ-1)*(1/(1-γ):ℝ)^b)
  have h₀ : 1/2 < (B-ν*A^2)/C := by
    rw [lt_div_iff₀ hC]
    unfold B
    linarith only [hL]
  obtain ⟨d,hd,hd'⟩ := exists_between h₀
  have hd₀ : 0 < d := lt_trans (by norm_num) hd
  have hd₁ : d*C + ν*A^2 < B := by linarith only [(lt_div_iff₀ hC).mp hd']
  have hs := (cutoff_ratio hγ hγ' b (2*L) hA).eventually_const_lt hd₁
  have hq : ∀ᶠ t in 𝓝[<] T, (|X.b 0| + |X.b t| + X.F t)/2 ≤ d*X.F t := by
    filter_upwards [(modal_ratio h hb).eventually_lt_const hd,
      (cumulative_diverges h hb).eventually (eventually_gt_atTop 0)] with t ht hf
    exact ((div_lt_iff₀ hf).mp ht).le
  have hq' := Flow.remaining_eventually (T := T)
    (P := fun _ t => (|X.b 0| + |X.b t| + X.F t)/2 ≤ d*X.F t) hq
  apply rate_covers_tail (b := b) hγ' hA
  filter_upwards [Ioo_mem_nhdsGT h.positive,Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1),
    (rate_tendsto hγ' b).eventually (eventually_gt_atTop 0), hq', hi, hs,hP]
    with y hy hy' hR hQ hi' hbound hPy
  refine ⟨y,hy,hPy,?_⟩
  have hx := mul_pos hA hR
  have hh := (lt_div_iff₀ (profileTime_pos _ _ hy'.1 hy'.2)).mp hbound
  rw [profileTime_rate_sq hγ' b hy'.1 hy'.2] at hi' hh
  rw [← div_div,← le_sub_iff_add_le,div_le_iff₀ hx]
  linarith only [hh,hQ,mul_le_mul_of_nonneg_left hi' hd₀.le]

private theorem mean_chain (h : X.Valid T) (n : ℕ) (ht : t ∈ Ico 0 T)
    {a W B : ℝ} (ha : 0 ≤ a)
    (hc : X.e n t ≤ exp W * (X.C*a) ∧ a ≤ exp W * (X.C*X.e n t))
    (hB : (|X.b 0| + |X.b t| + X.F t)/(2*freq n) + W ≤ B) :
    a ≤ X.C^2 * X.e n 0 * exp B ∧ X.e n 0 ≤ X.C^2 * a * exp B := by
  have hC := zero_lt_one.trans_le h.C_ge
  let V := (|X.b 0| + |X.b t| + X.F t)/(2*freq n)
  constructor
  · calc
      a ≤ exp W * (X.C*X.e n t) := hc.2
      _ ≤ exp W * (X.C*(X.C * X.e n 0 * exp V)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.sharp_bound n ht) hC.le)
          (exp_pos _).le
      _ = X.C^2 * X.e n 0 * exp (V+W) := by rw [exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hB)
        (mul_nonneg (sq_nonneg _) (X.e_nonneg ..))
  · calc
      X.e n 0 ≤ X.C * X.e n t * exp V := sharp_reverse h n ht
      _ ≤ X.C * (exp W * (X.C*a)) * exp V :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc.1 hC.le) (exp_pos _).le
      _ = X.C^2 * a * exp (V+W) := by rw [exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hB) (by positivity)

theorem TracePair.mode_transfer_mean (h : TracePair T u p q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (hb : unbounded T u)
    (hω : MeanStiffnessRate T u ω)
    (hγ : 0 < γ) (hγ' : γ < 1) (hA : 0 < A) (hC : 0 < C)
    (hi : ∀ᶠ y in 𝓝[>] (0:ℝ), I T u y ≤ C * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) y)
    (hL : meanLoss ω γ b C A < L) :
    let c := (Flow.physical T u).C^2
    ∀ᶠ n in atTop, p n^2 + q n^2 ≤ c * inputEnergy u₀ u₁ n * exp (2*L*weight γ b (freq n)) ∧
      inputEnergy u₀ u₁ n ≤ c * (p n^2 + q n^2) * exp (2*L*weight γ b (freq n)) := by
  let K := 2*L*A^2 * (A^(γ-1)*(1/(1-γ):ℝ)^b)
  have hK : C/2 + ω*A^2 < K := (meanLoss_lt hγ' hA).mp hL
  obtain ⟨ν,hν,hν'⟩ := exists_between
    (show ω < (K-C/2)/A^2 by rw [lt_div_iff₀ (by positivity)]; linarith only [hK])
  have hv : C/2 + ν*A^2 < K := by linarith only [(lt_div_iff₀ (sq_pos_of_pos hA)).mp hν']
  have hs := mean_scale (valid hu hT) hb (h.compare_at_mean hu hT hω hν) hγ hγ' hA hC hi hv
  have hf : Tendsto freq atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ => show (n : ℝ) ≤ freq n from
      le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  filter_upwards [hf.eventually hs] with n hn
  obtain ⟨y,hy,hc,hB⟩ := hn
  rw [inputEnergy_modal hu]
  exact mean_chain (valid hu hT) n ⟨(sub_pos.mpr hy.2).le,sub_lt_self T hy.1⟩
    (add_nonneg (sq_nonneg _) (sq_nonneg _)) (hc n) hB

#print axioms meanLoss_lt
#print axioms TracePair.mode_transfer_mean

end Kirchhoff.Sharp
