module

public import Kirchhoff.Sharp.AsymptoticPrefixTailPair

@[expose] public section

noncomputable section

/-!
# An identity with two finite cutoffs

The primary cutoff is N. The auxiliary cutoff L retains a finite
number of cross terms in the oscillatory part only. The omitted
energy H and the mean term are kept exact.
-/

namespace Kirchhoff.Sharp.Prefix.Tail

open Real Set Filter Finset Necessary
open scoped Topology

variable {X : Flow} {T t : ℝ} {i j N L : ℕ}

def dD (X : Flow) (N : ℕ) (t : ℝ) :=
  dc X N t * (gap X N t-D X N t) / c X N t

def fixed (X : Flow) (N : ℕ) (t : ℝ) := w N * (H X N t / root X N t)

def mean (X : Flow) (i N : ℕ) (t : ℝ) :=
  w i * s X i t * (invR X N t * D X N t)

def meanErr (X : Flow) (i N : ℕ) (t : ℝ) :=
  w i * s X i t * (dInvR X N t * D X N t + invR X N t * dD X N t)

def mixed (X : Flow) (i N L : ℕ) (t : ℝ) :=
  mean X i N t + ∑ j ∈ window N L, osc X i N j t

def mixedSlope (X : Flow) (i N L : ℕ) (t : ℝ) :=
  w i * z X i t * (invR X N t * D X N t) + meanErr X i N t +
    (invR X N t * (w N-w i) * z X i t * (∑ j ∈ window N L, a X N j t) +
      ∑ j ∈ window N L, oscErr X i N j t)

def mismatchN (X : Flow) (i N : ℕ) (t : ℝ) :=
  w i * (z X i t * gap X N t) * ((root X N t)⁻¹ - (root X i t)⁻¹)

def omitted (X : Flow) (i N L : ℕ) (t : ℝ) :=
  invR X N t * (w N-w i) * z X i t *
    (D X N t - 2 * gap X N t - (∑ j ∈ window N L, a X N j t))

def mixedErr (X : Flow) (i N L : ℕ) (t : ℝ) :=
  meanErr X i N t + (∑ j ∈ window N L, oscErr X i N j t) +
    mismatchN X i N t - omitted X i N L t

def P (X : Flow) (N L : ℕ) (t : ℝ) :=
  W X N t + fixed X N t + ∑ i ∈ range N, mixed X i N L t

def slope (X : Flow) (N L : ℕ) (t : ℝ) :=
  (∑ i ∈ range N, rowErr X i t) + ∑ i ∈ range N, mixedErr X i N L t

theorem D_deriv (h : X.Valid T) (ht : t ∈ Ico 0 T) (N : ℕ) :
    HasDerivWithinAt (D X N) (dD X N t) (Ici 0) t := by
  have hc := c_pos X N t
  apply ((H_deriv h ht N).div (c_deriv h ht N) hc.ne').congr_deriv
  rw [dD,D]
  field_simp

theorem fixed_deriv (h : X.Valid T) (ht : t ∈ Ico 0 T) (N : ℕ) :
    HasDerivWithinAt (fixed X N)
      (invR X N t * w N * (2 * gap X N t-D X N t) * dc X N t) (Ici 0) t := by
  have hr := root_pos X N t
  have hc := c_pos X N t
  apply (((H_deriv h ht N).div (root_deriv h ht N) hr.ne').const_mul (w N)).congr_deriv
  rw [invR,D]
  field_simp
  simp only [root_sq]
  ring

theorem mean_deriv (h : X.Valid T) (ht : t ∈ Ico 0 T) (i N : ℕ) :
    HasDerivWithinAt (mean X i N)
      (w i * z X i t * (invR X N t * D X N t) + meanErr X i N t) (Ici 0) t :=
  ((s_deriv h ht i).const_mul (w i)).fun_mul ((invR_deriv h ht N).fun_mul (D_deriv h ht N))

theorem mixed_deriv (h : X.Valid T) (ht : t ∈ Ico 0 T) (hi : i < N) (L : ℕ) :
    HasDerivWithinAt (mixed X i N L) (mixedSlope X i N L t) (Ici 0) t := by
  have hs := HasDerivWithinAt.fun_sum (u := window N L)
    fun j hj => osc_deriv h ht hi (mem_window.mp hj).1
  apply ((mean_deriv h ht i N).fun_add hs).congr_deriv
  rw [sum_add_distrib, ← mul_sum,mixedSlope]

theorem mixed_identity (X : Flow) (i N L : ℕ) (t : ℝ) :
    mixedSlope X i N L t + invR X N t * w N * (2 * gap X N t-D X N t) * z X i t -
      flux X i t * gap X N t = mixedErr X i N L t := by
  unfold mixedSlope mixedErr mismatchN omitted invR flux
  ring

theorem P_deriv (h : X.Valid T) (ht : t ∈ Ico 0 T) (N L : ℕ) :
    HasDerivWithinAt (P X N L) (slope X N L t) (Ici 0) t := by
  have hs := HasDerivWithinAt.fun_sum (u := range N)
    fun i hi => mixed_deriv h ht (mem_range.mp hi) L
  apply (((W_deriv h ht N).fun_add (fixed_deriv h ht N)).fun_add hs).congr_deriv
  have he := sum_congr (s₁ := range N) rfl (fun i _ => mixed_identity X i N L t)
  rw [sum_sub_distrib,sum_add_distrib, ← mul_sum, ← sum_mul] at he
  unfold velocityW slope totalFlux dc
  linarith only [he]

#print axioms P_deriv

end Kirchhoff.Sharp.Prefix.Tail

/-!
## A cubic bound independent of the primary cutoff

The only error with a fixed factor of the primary cutoff is
multiplied by the energy beyond the auxiliary cutoff. The latter
can be made uniformly small on each compact time interval.
-/

namespace Kirchhoff.Sharp.Prefix.Tail

open Real Set Filter Finset Necessary
open scoped Topology

variable {X : Flow} {T t : ℝ} {i j N L : ℕ}

namespace Bounds

theorem D_nonneg (h : Bounds X t) (N : ℕ) : 0 ≤ D X N t :=
  div_nonneg (h.nonneg _) (c_pos ..).le

theorem D_le (h : Bounds X t) (N : ℕ) : D X N t ≤ H X N t :=
  div_le_self (h.nonneg _) (c_ge ..)

theorem dD_le (h : Bounds X t) (N : ℕ) :
    |dD X N t| ≤ 2 * (w N * Y X N t * H X N t) := by
  have hi : |gap X N t - D X N t| ≤ 2 * H X N t := by
    rw [abs_le]
    constructor <;> linarith only [h.energy N,h.strain N,h.D_nonneg N,h.D_le N]
  rw [dD,abs_div,abs_of_pos (c_pos ..)]
  apply (div_le_self (abs_nonneg _) (c_ge ..)).trans
  rw [abs_mul]
  exact (mul_le_mul (h.abs_dc N) hi (abs_nonneg _)
    (mul_nonneg (w_pos _).le (h.nonnegY _))).trans_eq (by ring)

theorem meanErr_le (h : Bounds X t) (i N : ℕ) :
    |meanErr X i N t| ≤ 3 * Y X N t * (w i * X.e i t) * (w N * H X N t) := by
  have hy := h.nonnegY N
  have he := h.nonneg N
  have hw := w_pos N
  have ha := mul_le_mul (h.dInvR_le N) (h.D_le N) (h.D_nonneg N) (by positivity)
  have hb := mul_le_mul (invR_le X N t) (h.dD_le N) (abs_nonneg _) zero_le_one
  have hh : |dInvR X N t * D X N t + invR X N t * dD X N t| ≤
      3 * w N * Y X N t * H X N t := by
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (h.D_nonneg N)]
    linarith only [ha,hb]
  rw [meanErr,abs_mul,abs_of_nonneg (mul_nonneg (w_pos _).le (s_nonneg ..))]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (s_le X i t) (w_pos i).le)
    hh (abs_nonneg _) (mul_nonneg (w_pos i).le (X.e_nonneg i t))).trans_eq (by ring)

theorem sum_oscErr_le (h : Bounds X t) (hi : i < N) (hn : N ≤ L) :
    |∑ j ∈ window N L, oscErr X i N j t| ≤
      11 * Y X N t * (w i * X.e i t) * (w N * H X N t) := by
  have hw := w_pos i
  have he := X.e_nonneg i t
  have hy := h.nonnegY N
  apply (abs_sum_le_sum_abs ..).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h.outside hn) (w_pos _).le) (by positivity))
  rw [mul_sum,mul_sum]
  exact sum_le_sum fun _ hj => h.oscErr_le hi (mem_window.mp hj).1

theorem omitted_le (h : Bounds X t) (hi : i < N) (hn : N ≤ L) :
    |omitted X i N L t| ≤
      (Y X N t^2 + 3 * freq N * H X L t) * (w i * X.e i t) := by
  have he := X.e_nonneg i t
  have hw := w_pos i
  have hn' := w_pos N
  have hf := freq_pos N
  have hk := h.nonneg N
  have hl := h.nonneg L
  have ha : |invR X N t * (w N-w i) * z X i t| ≤ freq N * (w i * X.e i t) := by
    have hd : |w N-w i| ≤ w N := by
      rw [abs_of_nonneg (sub_nonneg.mpr (w_mono hi.le))]
      exact sub_le_self _ hw.le
    rw [abs_mul,abs_mul]
    have hb := mul_le_mul (invR_le X N t) hd (abs_nonneg _) zero_le_one
    apply (mul_le_mul hb (abs_z X i t) (abs_nonneg _) (by positivity)).trans
    rw [← w_mul N, ← w_mul i]
    have hh := mul_le_mul_of_nonneg_right (w_mono hi.le)
      (by positivity : 0 ≤ w N * w i * X.e i t)
    linarith only [hh]
  rw [omitted,abs_mul]
  apply (mul_le_mul ha (h.abs_window hn) (abs_nonneg _) (by positivity)).trans
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ w N * H X N t) (charge_le X N t) 2
  rw [mul_pow,w_sq] at hp
  linarith only [mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ w i * X.e i t)]

theorem mixedErr_le (h : Bounds X t) (hi : i < N) (hn : N ≤ L) :
    |mixedErr X i N L t| ≤
      (16 * Y X N t^2 + 3 * freq N * H X L t) * (w i * X.e i t) := by
  have h₁ := (abs_add_le ..).trans (add_le_add (h.meanErr_le i N) (h.sum_oscErr_le hi hn))
  have h₂ := (abs_add_le ..).trans (add_le_add h₁ (h.mismatch_le hi))
  have h₃ := (abs_sub ..).trans (add_le_add h₂ (h.omitted_le hi hn))
  apply h₃.trans
  have hy := h.nonnegY N
  have he := X.e_nonneg i t
  have hw := w_pos i
  linarith only [mul_le_mul_of_nonneg_left (charge_le X N t)
    (by positivity : 0 ≤ Y X N t * (w i * X.e i t))]

theorem slope_le (h : Bounds X t) (hn : N ≤ L) :
    |slope X N L t| ≤ 32 * Y X N t^3 + 3 * freq N * moment X N t * H X L t := by
  have hh : |∑ i ∈ range N, mixedErr X i N L t| ≤
      (16 * Y X N t^2 + 3 * freq N * H X L t) * moment X N t := by
    rw [moment,mul_sum]
    exact (abs_sum_le_sum_abs ..).trans
      (sum_le_sum fun _ hi => h.mixedErr_le (mem_range.mp hi) hn)
  apply (abs_add_le ..).trans
  linarith only [h.low_residual N,hh,mul_le_mul_of_nonneg_left (h.moment_le N)
    (sq_nonneg (Y X N t))]

end Bounds

#print axioms Bounds.omitted_le
#print axioms Bounds.slope_le

end Kirchhoff.Sharp.Prefix.Tail

/-!
## Uniform comparison for the two-cutoff energy

The first cutoff can be chosen above a fixed threshold on a late
time interval when the terminal state retains all the energy.
The estimates are then independent of the second cutoff.
-/

namespace Kirchhoff.Sharp.Prefix.Tail

open Real Set Filter Finset Necessary
open scoped Topology

variable {X : Flow} {T t : ℝ} {i j N L : ℕ}

variable {U B : ℝ}

theorem W_moment (h : X.Valid T) (ht : t ∈ Ico 0 T) (hk : Control X t U) (N : ℕ) :
    W X N t ≤ A X * moment X N t := by
  have h₁ : (∑ i ∈ range N, X.C * (w i * X.e i t)) = X.C * moment X N t :=
    (mul_sum ..).symm
  have h₂ := mul_le_mul_of_nonneg_left (sum_e_le h ht (range N))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (moment_nonneg X N t))
  rw [mul_sum] at h₂
  refine le_trans ?_ ((add_le_add h₁.le h₂).trans_eq (by unfold A; ring))
  rw [← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have hh := ((le_abs_self _).trans (row_correction X i t)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (moment_mono X t (mem_range.mp hi).le) (by norm_num : (0:ℝ) ≤ 3)) (X.e_nonneg ..))
  linarith only [hh,(base_bounds h ht hk i).2]

def shifted (X : Flow) (B : ℝ) (N L : ℕ) (t : ℝ) := 1 + (B + P X N L t)

def scale (X : Flow) := X.C + 6 * X.E + 1

def speed (X : Flow) := 1 + 32 * (4 * √X.C)^3

theorem shifted_deriv (h : X.Valid T) (ht : t ∈ Ico 0 T) (B : ℝ) (N L : ℕ) :
    HasDerivWithinAt (shifted X B N L) (slope X N L t) (Ici 0) t :=
  ((P_deriv h ht N L).const_add B).const_add 1

namespace Bounds

theorem mean_le (h : Bounds X t) (i N : ℕ) :
    |mean X i N t| ≤ w i * X.e i t * H X N t := by
  rw [mean,abs_mul,abs_mul,abs_of_pos (w_pos i),abs_of_nonneg (s_nonneg ..),
    abs_mul,abs_of_nonneg (h.D_nonneg _)]
  refine mul_le_mul (mul_le_mul_of_nonneg_left (s_le ..) (w_pos _).le)
    ?_ (mul_nonneg (abs_nonneg _) (h.D_nonneg _)) (mul_nonneg (w_pos _).le (X.e_nonneg ..))
  exact (mul_le_mul (invR_le ..) (h.D_le N) (h.D_nonneg N) zero_le_one).trans_eq (one_mul _)

theorem sum_osc_le (h : Bounds X t) (hi : i < N) (hn : N ≤ L) :
    |∑ j ∈ window N L, osc X i N j t| ≤ 2 * (w i * X.e i t * H X N t) := by
  have hw := w_pos i
  have he := X.e_nonneg i t
  apply (abs_sum_le_sum_abs ..).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h.outside hn) (by positivity)) (by norm_num))
  rw [mul_sum,mul_sum]
  exact sum_le_sum fun _ hj => osc_le X t hi (mem_window.mp hj).1

theorem mixed_le (h : Bounds X t) (hn : N ≤ L) :
    |∑ i ∈ range N, mixed X i N L t| ≤ 3 * moment X N t * H X N t := by
  rw [moment,mul_sum,sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi => ?_)
  exact ((abs_add_le ..).trans (add_le_add (h.mean_le i N)
    (h.sum_osc_le (mem_range.mp hi) hn))).trans_eq (by ring)

theorem fixed_bounds (h : Bounds X t) (hv : X.Valid T) (ht : t ∈ Ico 0 T)
    (hk : Control X t U) (N : ℕ) :
    w N * H X N t ≤ √X.C * fixed X N t ∧ fixed X N t ≤ w N * H X N t := by
  have hr : root X N t ≤ √X.C := sqrt_le_sqrt ((hk.c_le N).trans (hv.upper t ht))
  have hs := root_pos X N t
  have hw := w_pos N
  have he := h.nonneg N
  rw [fixed,mul_left_comm]
  refine ⟨mul_le_mul_of_nonneg_left ?_ hw.le,
    mul_le_mul_of_nonneg_left (div_le_self he (root_ge ..)) hw.le⟩
  exact (mul_div_cancel₀ (H X N t) hs.ne').ge.trans
    (mul_le_mul_of_nonneg_right hr (by positivity))

theorem lower (h : Bounds X t) (hv : X.Valid T) (ht : t ∈ Ico 0 T) (hk : Control X t U)
    (hn : N ≤ L) (hl : moment X N t ≤ 2 * √X.C * (B + W X N t))
    (hs : 12 * √X.C * H X N t ≤ 1) :
    1 ≤ shifted X B N L t ∧ Y X N t ≤ 4 * √X.C * shifted X B N L t := by
  have hp := sqrt_pos_of_pos (zero_lt_one.trans_le hv.C_ge)
  have hi := (abs_le.mp (h.mixed_le hn)).1
  have hf := (h.fixed_bounds hv ht hk N).1
  have hm := mul_le_mul_of_nonneg_right hs (moment_nonneg X N t)
  have he := mul_nonneg (w_pos N).le (h.nonneg N)
  have ha : Y X N t ≤ 4 * √X.C * (B + P X N L t) := by
    unfold Y P
    linarith only [hl,hf,he,hm,mul_le_mul_of_nonneg_left hi hp.le]
  have hb := nonneg_of_mul_nonneg_right ((h.nonnegY N).trans ha)
    (mul_pos (by norm_num : (0:ℝ) < 4) hp)
  refine ⟨le_add_of_nonneg_right hb,?_⟩
  unfold shifted
  linarith only [ha,hp]

theorem upper (h : Bounds X t) (hv : X.Valid T) (ht : t ∈ Ico 0 T) (hk : Control X t U)
    (hn : N ≤ L) (B : ℝ) :
    shifted X B N L t ≤ 1 + B + scale X * Y X N t := by
  have he := (h.nonneg N).trans (H_le X N t)
  have hc := zero_le_one.trans hv.C_ge
  have hh := (abs_le.mp (h.mixed_le hn)).2
  have ha := h.moment_le N
  have hb := (h.fixed_bounds hv ht hk N).2.trans (charge_le X N t)
  have hw := W_moment hv ht hk N
  unfold A at hw
  unfold shifted P scale
  linarith only [hw,hh,hb,mul_le_mul_of_nonneg_left ha hc,mul_le_mul_of_nonneg_left ha he,
    mul_le_mul_of_nonneg_left (H_le X N t) (moment_nonneg X N t)]

theorem derivative_le (h : Bounds X t) (hn : N ≤ L)
    (hl : 1 ≤ shifted X B N L t ∧ Y X N t ≤ 4 * √X.C * shifted X B N L t)
    (hg : 3 * freq N * moment X N t * H X L t ≤ 1) :
    |slope X N L t| ≤ speed X * shifted X B N L t ^ 3 := by
  have hs := pow_le_pow_left₀ (h.nonnegY _) hl.2 3
  rw [mul_pow] at hs
  unfold speed
  linarith only [hs,hg,h.slope_le hn,one_le_pow₀ (n := 3) hl.1]

end Bounds

#print axioms Bounds.lower
#print axioms Bounds.upper
#print axioms Bounds.derivative_le

end Kirchhoff.Sharp.Prefix.Tail
