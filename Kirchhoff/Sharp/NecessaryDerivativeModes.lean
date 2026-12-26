module

public import Kirchhoff.Sharp.WeakTraceGraph
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

/-!
# Difference quotients at the weak terminal trace

The fixed-coordinate derivative extends to the terminal time.
Below a multiple of reciprocal time, the comparison with the terminal
modal energy gives a summable majorant. Above this cutoff the quotient
is controlled directly by the endpoint amplitudes.
-/

noncomputable section
namespace Kirchhoff.Sharp.TerminalDifference

open Real Set Filter Necessary
open scoped Topology

variable {X : Flow} {T t B K : ℝ} {p q : ℕ → ℝ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

def error (X : Flow) (T : ℝ) (p q : ℕ → ℝ) (t : ℝ) (n : ℕ) :=
  (p n / freq n - X.q n t) / (T-t) - q n

private theorem error_le (h : X.Valid T) (ht : t ∈ Ico 0 T) (n : ℕ)
    (hp : Tendsto (fun r => freq n * X.q n r) (𝓝[<] T) (𝓝 (p n)))
    (hb : ∀ s ∈ Ico t T, |X.p n s - q n| ≤ B) :
    |error X T p q t n| ≤ B := by
  let F := fun s => X.q n s - q n * s
  let G := fun s => X.p n s - q n
  have hd (s : ℝ) (hs : s ∈ Ico t T) : HasDerivWithinAt F (G s) (Ico t T) s := by
    have hv := (h.dq n s ⟨ht.1.trans hs.1,hs.2⟩).mono
      (show Ico t T ⊆ Ici 0 from fun _ hr => ht.1.trans hr.1)
    apply (hv.sub ((hasDerivAt_id' s).const_mul (q n)).hasDerivWithinAt).congr_deriv
    simp [G]
  have hg (s : ℝ) (hs : s ∈ Ico t T) : ‖G s‖ ≤ B := by
    rw [Real.norm_eq_abs]
    exact hb s hs
  have hx : Tendsto (X.q n) (𝓝[<] T) (𝓝 (p n / freq n)) := by
    apply (hp.div_const (freq n)).congr'
    exact Eventually.of_forall fun _ => mul_div_cancel_left₀ _ (freq_pos n).ne'
  have hi : Tendsto (fun s => s) (𝓝[<] T) (𝓝 T) := tendsto_id'.mpr nhdsWithin_le_nhds
  have hl : |(p n / freq n - q n * T) - F t| ≤ B * (T-t) := by
    apply le_of_tendsto_of_tendsto (((hx.sub (hi.const_mul (q n))).sub_const (F t)).abs)
      ((hi.sub_const t).const_mul B)
    filter_upwards [Ico_mem_nhdsLT ht.2] with s hs
    have hm := (convex_Ico (𝕜 := ℝ) t T).norm_image_sub_le_of_norm_hasDerivWithin_le
      hd hg ⟨le_rfl,ht.2⟩ hs
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs.1)] at hm
    exact hm
  have hy := sub_pos.mpr ht.2
  rw [error,div_sub' hy.ne',abs_div,abs_of_pos hy,div_le_iff₀ hy]
  apply le_trans _ hl
  exact le_of_eq (congrArg (fun x : ℝ => |x|) (by unfold F; ring))

theorem fixed_error (h : TracePair T u p q) (hu : SmoothSolution u T u₀ u₁)
    (hT : 0 < T) (n : ℕ) :
    Tendsto (fun t => error (Flow.physical T u) T p q t n) (𝓝[<] T) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨a,ha,hb⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (Metric.tendsto_nhds.mp (h.coord n).2 (ε/2) (half_pos hε))
  filter_upwards [Ico_mem_nhdsLT hT,Ioo_mem_nhdsLT ha] with t ht ht'
  rw [Real.dist_eq,sub_zero]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply error_le (valid hu hT) ht n (h.coord n).1
  intro s hs
  have hh := hb (show s ∈ Ioo a T from ⟨ht'.1.trans_le hs.1,hs.2⟩)
  change dist (coeff (velocity u s) n) (q n) < ε/2 at hh
  rw [Real.dist_eq] at hh
  exact hh.le

def envelope (X : Flow) (K : ℝ) := 2*(exp ((X.C-1)*K)+1) + 3/K^2 + 3

private theorem high_error (hK : 0 < K) (hy : 0 < T-t)
    (n : ℕ) (hn : K < (T-t) * freq n) :
    error X T p q t n ^ 2 ≤ envelope X K * (p n^2+q n^2) + 3/K^2 * X.e n t := by
  let z := (T-t)*freq n
  have hz : K^2 ≤ z^2 := pow_le_pow_left₀ hK.le hn.le 2
  let a := p n / z
  let b := (freq n * X.q n t) / z
  have hf := freq_pos n
  have he : error X T p q t n = a-b-q n := by unfold error a b z; field_simp
  have ha : a^2 ≤ (p n^2+q n^2)/K^2 := by
    rw [show a = p n / z from rfl,div_pow]
    exact (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hz).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg K))
  have hb : b^2 ≤ X.e n t/K^2 := by
    rw [show b = (freq n * X.q n t) / z from rfl,div_pow,Flow.e,← mul_pow]
    exact (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hz).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg K))
  rw [he]
  have hq : q n^2 ≤ p n^2+q n^2 := le_add_of_nonneg_left (sq_nonneg _)
  have hm : 3/K^2 + 3 ≤ envelope X K := by
    unfold envelope
    linarith only [exp_pos ((X.C-1)*K)]
  have hm' := mul_le_mul_of_nonneg_right hm (add_nonneg (sq_nonneg (p n)) (sq_nonneg (q n)))
  simp only [div_eq_mul_inv] at ha hb hm' ⊢
  linarith only [ha,hb,hq,hm',sq_nonneg (a+b),sq_nonneg (a+q n),sq_nonneg (b-q n)]

theorem error_bound (h : TracePair T u p q) (hu : SmoothSolution u T u₀ u₁)
    (hT : 0 < T) (hK : 0 < K) (ht : t ∈ Ico 0 T) (n : ℕ) :
    let X := Flow.physical T u
    error X T p q t n ^ 2 ≤ envelope X K * (p n^2+q n^2) + 3/K^2 * X.e n t := by
  intro X
  rcases le_or_gt ((T-t)*freq n) K with hn|hn
  · let B := envelope X K * (p n^2+q n^2)
    have hp : 0 ≤ B := by unfold B envelope; positivity
    have hv := valid hu hT
    have he : |error X T p q t n| ≤ √B := by
      apply error_le hv ht n (h.coord n).1
      intro s hs
      have hs' : s ∈ Ico 0 T := ⟨ht.1.trans hs.1,hs.2⟩
      have hh := (fixed_limit_compare hv n hs' (h.coord n).1 (h.coord n).2).1
      have hle : (X.C-1)*freq n*(T-s) ≤ (X.C-1)*K := by
        rw [mul_assoc,mul_comm (freq n)]
        exact mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right (sub_le_sub_left hs.1 _) (freq_pos n).le).trans hn)
          (sub_nonneg.mpr hv.C_ge)
      have henergy : X.e n s ≤ exp ((X.C-1)*K) * (p n^2+q n^2) :=
        hh.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hle) (by positivity))
      have hx : X.p n s ^ 2 ≤ X.e n s :=
        le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      have hm : 2*(exp ((X.C-1)*K)+1) ≤ envelope X K := by
        unfold envelope
        linarith only [show 0 ≤ 3/K^2 by positivity]
      have hm' := mul_le_mul_of_nonneg_right hm (add_nonneg (sq_nonneg (p n)) (sq_nonneg (q n)))
      apply (sq_le_sq₀ (abs_nonneg _) (sqrt_nonneg _)).mp
      rw [sq_abs,sq_sqrt hp]
      unfold B
      linarith only [henergy,hx,hm',sq_nonneg (p n),sq_nonneg (X.p n s+q n)]
    have hh := pow_le_pow_left₀ (abs_nonneg _) he 2
    rw [sq_abs,sq_sqrt hp] at hh
    exact hh.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (X.e_nonneg ..)))
  · exact high_error hK (sub_pos.mpr ht.2) n hn

#print axioms fixed_error
#print axioms error_bound

end Kirchhoff.Sharp.TerminalDifference
