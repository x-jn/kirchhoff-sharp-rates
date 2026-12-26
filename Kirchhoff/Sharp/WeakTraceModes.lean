module

public import Kirchhoff.Gevrey.Necessary

@[expose] public section

/-!
# Fixed-mode limits at the terminal time

A bound on the stiffness is sufficient. Each fixed pair is Lipschitz
and its squared norm can change by at most a finite exponential factor.
No bound on the total variation of the stiffness near T is used.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {X : Flow} {T t : ℝ}

private theorem left_limit {f g : ℝ → ℝ} {L : ℝ} (hT : 0 < T) (hL : 0 ≤ L)
    (hd : ∀ y ∈ Ico 0 T, HasDerivWithinAt f (g y) (Ici 0) y)
    (hb : ∀ y ∈ Ico 0 T, ‖g y‖ ≤ L) :
    ∃ p, Tendsto f (𝓝[<] T) (𝓝 p) := by
  have hder : ∀ y ∈ Ico 0 T, HasDerivWithinAt f (g y) (Ico 0 T) y :=
    fun _ hy => (hd _ hy).mono Ico_subset_Ici_self
  have ht : Tendsto (fun t => t) (𝓝[<] T) (𝓝 T) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun t => L * dist t T) (𝓝[<] T) (𝓝 0) := by
    simpa only [dist_self, mul_zero] using
      (ht.dist (tendsto_const_nhds (x := T))).const_mul L
  refine cauchy_map_iff_exists_tendsto.mp (Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩)
  intro ε hε
  have hmem : {t | t ∈ Ico 0 T ∧ L * dist t T < ε / 2} ∈ 𝓝[<] T :=
    inter_mem (Ico_mem_nhdsLT hT) (hlim.eventually_lt_const (half_pos hε))
  refine ⟨_, image_mem_map hmem, ?_⟩
  rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩ _ ⟨y, ⟨hy, hy'⟩, rfl⟩
  calc
    _ ≤ L * dist x y := by
      rw [dist_eq_norm, dist_eq_norm]
      exact (convex_Ico (𝕜 := ℝ) 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le
        hder hb hy hx
    _ ≤ L * (dist x T + dist y T) := mul_le_mul_of_nonneg_left (dist_triangle_right _ _ _) hL
    _ < ε := by rw [mul_add]; exact (add_lt_add hx' hy').trans_eq (add_halves ε)

private theorem modes_bound (h : X.Valid T) (n : ℕ) (ht : t ∈ Ico 0 T) :
    |X.p n t| ≤ X.E + 1 ∧ |freq n * X.q n t| ≤ X.E + 1 := by
  have he := h.energy _ ht
  have hl := he.summable.le_tsum n (fun j _ => X.e_nonneg j t)
  rw [he.tsum_eq, Flow.e, ← mul_pow] at hl
  constructor <;> rw [abs_le] <;> constructor <;>
    nlinarith only [hl, sq_nonneg (X.c t - 1), sq_nonneg (X.p n t),
      sq_nonneg (freq n * X.q n t), sq_nonneg (X.p n t + 1/2),
      sq_nonneg (X.p n t - 1/2), sq_nonneg (freq n * X.q n t + 1/2),
      sq_nonneg (freq n * X.q n t - 1/2)]

theorem fixed_limits (h : X.Valid T) (n : ℕ) :
    ∃ p q : ℝ, Tendsto (fun t => freq n * X.q n t) (𝓝[<] T) (𝓝 p) ∧
      Tendsto (X.p n) (𝓝[<] T) (𝓝 q) := by
  have he := (abs_nonneg _).trans (modes_bound h n h.zero).1
  have hc := zero_lt_one.trans_le h.C_ge
  have hf := freq_pos n
  obtain ⟨p,hp⟩ := left_limit (f := X.q n) h.positive he (h.dq n)
    (fun _ ht => by rw [Real.norm_eq_abs]; exact (modes_bound h n ht).1)
  have hv (t : ℝ) (ht : t ∈ Ico 0 T) :
      ‖-(X.c t * freq n ^ 2 * X.q n t)‖ ≤ X.C * freq n * (X.E + 1) := by
    rw [norm_neg, Real.norm_eq_abs, sq, ← mul_assoc, mul_assoc (X.c t * freq n),
      abs_mul, abs_of_pos (mul_pos (h.c_pos ht) hf)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (h.upper _ ht) hf.le)
      (modes_bound h n ht).2 (abs_nonneg _) (by positivity)
  obtain ⟨q,hq⟩ := left_limit h.positive (by positivity : 0 ≤ X.C * freq n * (X.E + 1))
    (h.dp n) hv
  exact ⟨_, q, hp.const_mul _, hq⟩

/-- A fixed mode cannot disappear in finite physical time. -/
theorem fixed_reverse (h : X.Valid T) (n : ℕ) {s : ℝ}
    (hs : s ∈ Ico 0 T) (ht : t ∈ Ico 0 T) (hst : s ≤ t) :
    X.e n s ≤ exp ((X.C - 1) * freq n * (t-s)) * X.e n t := by
  let A := (X.C - 1) * freq n
  let g (r : ℝ) := (1 - X.c r) * freq n * (2 * X.p n r * (freq n * X.q n r))
  have hd (r : ℝ) (hr : r ∈ Ico 0 T) :
      HasDerivWithinAt (X.e n) (g r) (Ico 0 T) r := by
    apply ((((h.dp n _ hr).fun_pow 2).fun_add
      (((h.dq n _ hr).fun_pow 2).const_mul (freq n ^ 2))).mono Ico_subset_Ici_self).congr_deriv
    unfold g
    push_cast
    ring
  have hpos (r : ℝ) (hr : r ∈ Ico 0 T) : 0 ≤ A * X.e n r + g r := by
    have hf := freq_pos n
    have h₁ := mul_nonneg (mul_nonneg (sub_nonneg.mpr (h.upper _ hr)) hf.le) (X.e_nonneg n r)
    have h₂ := mul_nonneg (mul_nonneg (sub_nonneg.mpr (h.lower _ hr)) hf.le)
      (sq_nonneg (X.p n r - freq n * X.q n r))
    unfold Flow.e at h₁
    unfold A g Flow.e
    linarith only [h₁,h₂]
  have hd' (r : ℝ) (hr : r ∈ Ico 0 T) :
      HasDerivWithinAt (fun v => exp (A*v) * X.e n v)
        (exp (A*r) * (A * X.e n r + g r)) (Ico 0 T) r := by
    apply (((hasDerivAt_id' r).const_mul A).exp.hasDerivWithinAt.mul (hd _ hr)).congr_deriv
    ring
  have hm : MonotoneOn (fun v => exp (A*v) * X.e n v) (Ico 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun r => exp (A*r) * (A * X.e n r + g r)) (convex_Ico ..)
      (fun _ hr => (hd' _ hr).continuousWithinAt)
      (fun _ hr => (hd' _ (interior_subset hr)).mono interior_subset)
      (fun _ hr => mul_nonneg (exp_pos _).le (hpos _ (interior_subset hr)))
  apply (mul_le_mul_iff_right₀ (exp_pos (A*s))).mp
  rw [← mul_assoc, ← Real.exp_add, show A*s + (X.C-1)*freq n*(t-s) = A*t by unfold A; ring]
  exact hm hs ht hst

theorem fixed_limit_compare (h : X.Valid T) (n : ℕ) (ht : t ∈ Ico 0 T)
    {p q : ℝ} (hp : Tendsto (fun r => freq n * X.q n r) (𝓝[<] T) (𝓝 p))
    (hq : Tendsto (X.p n) (𝓝[<] T) (𝓝 q)) :
    X.e n t ≤ exp ((X.C - 1) * freq n * (T-t)) * (p^2 + q^2) ∧
      p^2 + q^2 ≤ X.e n t * exp ((X.C - 1) * freq n * (T-t)) := by
  have he : Tendsto (X.e n) (𝓝[<] T) (𝓝 (p^2 + q^2)) := by
    rw [add_comm]
    unfold Flow.e
    simpa only [mul_pow] using (hq.pow 2).add (hp.pow 2)
  have hleft : Tendsto (fun r => r) (𝓝[<] T) (𝓝 T) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hscale := ((hleft.sub_const t).const_mul ((X.C - 1) * freq n)).rexp
  constructor
  · refine ge_of_tendsto (hscale.mul he) ?_
    filter_upwards [Ico_mem_nhdsLT ht.2] with r hr
    exact fixed_reverse h n ht ⟨ht.1.trans hr.1, hr.2⟩ hr.1
  · refine le_of_tendsto_of_tendsto he (hscale.const_mul (X.e n t)) ?_
    filter_upwards [Ico_mem_nhdsLT ht.2] with r hr
    exact h.short n ht ⟨ht.1.trans hr.1, hr.2⟩ hr.1

end Kirchhoff.Sharp

#print axioms Kirchhoff.Sharp.fixed_limits
#print axioms Kirchhoff.Sharp.fixed_limit_compare
