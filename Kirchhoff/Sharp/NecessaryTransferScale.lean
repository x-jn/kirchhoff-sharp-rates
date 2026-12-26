module

public import Kirchhoff.Sharp.NecessarySupportScale
public import Kirchhoff.Sharp.NecessaryReverse
public import Kirchhoff.Sharp.WeakTraceBarrier

@[expose] public section

/-!
# A symmetric bound between initial and terminal modes

The terminal comparison uses the short interval of length h. On the
preceding interval we bound the logarithmic change with both endpoint
corrections. Choosing the interval length separately for every large
frequency gives the same exponential loss in each direction.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {X : Flow} {T γ b A C L t : ℝ} {p q : ℕ → ℝ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

private theorem transfer_scale (h : X.Valid T) (hb : X.Unbounded T)
    (hγ : 0 < γ) (hγ' : γ < 1) (hA : 0 < A) (hC : 0 < C)
    (hi : ∀ᶠ y in 𝓝[>] (0:ℝ), X.F (T-y) ≤ C * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) y)
    (hL : C/2 + (X.C-1)*A^2 < 2*L*A^2 * (A^(γ-1)*(1/(1-γ):ℝ)^b)) :
    ∀ᶠ x in atTop, ∃ t ∈ Ico 0 T,
      (|X.b 0| + |X.b t| + X.F t)/(2*x) + (X.C-1)*x*(T-t) ≤ 2*L*weight γ b x := by
  let B := 2*L*A^2 * (A^(γ-1)*(1/(1-γ):ℝ)^b)
  have h₀ : 1/2 < (B-(X.C-1)*A^2)/C := by
    rw [lt_div_iff₀ hC]
    unfold B
    linarith only [hL]
  obtain ⟨d,hd,hd'⟩ := exists_between h₀
  have hd₀ : 0 < d := lt_trans (by norm_num) hd
  have hd₁ : d*C + (X.C-1)*A^2 < B := by linarith only [(lt_div_iff₀ hC).mp hd']
  have hs := (cutoff_ratio hγ hγ' b (2*L) hA).eventually_const_lt hd₁
  have hq : ∀ᶠ t in 𝓝[<] T, (|X.b 0| + |X.b t| + X.F t)/2 ≤ d*X.F t := by
    filter_upwards [(modal_ratio h hb).eventually_lt_const hd,
      (cumulative_diverges h hb).eventually (eventually_gt_atTop 0)] with t ht hf
    exact ((div_lt_iff₀ hf).mp ht).le
  have hq' := Flow.remaining_eventually (T := T)
    (P := fun _ t => (|X.b 0| + |X.b t| + X.F t)/2 ≤ d*X.F t) hq
  apply rate_covers_tail (b := b) hγ' hA
  filter_upwards [Ioo_mem_nhdsGT h.positive,Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1),
    (rate_tendsto hγ' b).eventually (eventually_gt_atTop 0), hq', hi, hs]
    with y hy hy' hR hQ hi' hbound
  refine ⟨T-y,⟨(sub_pos.mpr hy.2).le,sub_lt_self T hy.1⟩,?_⟩
  have hx := mul_pos hA hR
  have hh := (lt_div_iff₀ (profileTime_pos _ _ hy'.1 hy'.2)).mp hbound
  rw [profileTime_rate_sq hγ' b hy'.1 hy'.2] at hi' hh
  rw [sub_sub_cancel,← div_div,← le_sub_iff_add_le,div_le_iff₀ hx]
  linarith only [hh,hQ,mul_le_mul_of_nonneg_left hi' hd₀.le]

private theorem two_sided_mode (h : X.Valid T) (n : ℕ) (ht : t ∈ Ico 0 T)
    {p q B : ℝ} (hp : Tendsto (fun r => freq n * X.q n r) (𝓝[<] T) (𝓝 p))
    (hq : Tendsto (X.p n) (𝓝[<] T) (𝓝 q))
    (hB : (|X.b 0| + |X.b t| + X.F t)/(2*freq n) + (X.C-1)*freq n*(T-t) ≤ B) :
    p^2 + q^2 ≤ X.C * X.e n 0 * exp B ∧ X.e n 0 ≤ X.C * (p^2 + q^2) * exp B := by
  obtain ⟨hl,hu⟩ := fixed_limit_compare h n ht hp hq
  have hC := zero_lt_one.trans_le h.C_ge
  let V := (|X.b 0| + |X.b t| + X.F t)/(2*freq n)
  let W := (X.C-1)*freq n*(T-t)
  constructor
  · refine hu.trans ((mul_le_mul_of_nonneg_right (h.sharp_bound n ht) (exp_pos _).le).trans ?_)
    rw [mul_assoc (X.C * X.e n 0), ← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr hB) (mul_nonneg hC.le (X.e_nonneg ..))
  · calc
      X.e n 0 ≤ X.C * X.e n t * exp V := sharp_reverse h n ht
      _ ≤ X.C * (exp W * (p^2 + q^2)) * exp V :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hC.le) (exp_pos _).le
      _ = X.C * (p^2 + q^2) * exp (V+W) := by rw [exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hB) (by positivity)

theorem TracePair.mode_transfer (h : TracePair T u p q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (hb : unbounded T u)
    (hγ : 0 < γ) (hγ' : γ < 1) (hA : 0 < A) (hC : 0 < C)
    (hi : ∀ᶠ y in 𝓝[>] (0:ℝ), I T u y ≤ C * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) y)
    (hL : C/2 + ((Flow.physical T u).C-1)*A^2 < 2*L*A^2 * (A^(γ-1)*(1/(1-γ):ℝ)^b)) :
    let c := (Flow.physical T u).C
    ∀ᶠ n in atTop, p n^2 + q n^2 ≤ c * inputEnergy u₀ u₁ n * exp (2*L*weight γ b (freq n)) ∧
      inputEnergy u₀ u₁ n ≤ c * (p n^2 + q n^2) * exp (2*L*weight γ b (freq n)) := by
  have ht := transfer_scale (valid hu hT) hb hγ hγ' hA hC hi hL
  have hf : Tendsto freq atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ => show (n : ℝ) ≤ freq n from
      le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  filter_upwards [hf.eventually ht] with n hn
  obtain ⟨t,ht',hB⟩ := hn
  rw [inputEnergy_modal hu]
  exact two_sided_mode (valid hu hT) n ht' (h.coord n).1 (h.coord n).2 hB

#print axioms TracePair.mode_transfer

end Kirchhoff.Sharp
