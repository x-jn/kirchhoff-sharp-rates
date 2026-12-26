module

public import Kirchhoff.Sharp.AsymptoticPrefixTail

@[expose] public section

noncomputable section

/-!
# Two-frequency corrections across the cutoff

Both oscillators use the stiffness at the first omitted frequency.
The capped weight difference pays for one factor of the high
frequency when a derivative hits its phase.
-/

namespace Kirchhoff.Sharp.Prefix.Tail

open Real Set Filter Finset Necessary
open scoped Topology

variable {X : Flow} {T t : ℝ} {i j N L : ℕ}

def μ (i N j : ℕ) := (w N-w i) * freq i /
  (2 * (freq j-freq i) * (freq j+freq i))

def pN (i N j : ℕ) := freq i * μ i N j
def qN (i N j : ℕ) := freq j * μ i N j

theorem freq_lt (hij : i < j) : freq i < freq j :=
  add_lt_add_of_lt_of_le (Nat.cast_lt.mpr hij) le_rfl

theorem μ_nonneg (hi : i < N) (hj : N ≤ j) : 0 ≤ μ i N j := by
  have hp := sub_nonneg.mpr (w_mono hi.le)
  have hq := sub_pos.mpr (freq_lt (hi.trans_le hj))
  have hf := freq_pos i
  have hg := freq_pos j
  unfold μ
  positivity

theorem μ_bound (hi : i < N) (hj : N ≤ j) :
    freq j ^ 2 * μ i N j ≤ w i * freq N := by
  have hw := w_pos i
  have hh := w_pos N
  have hp := sub_nonneg.mpr (w_mono hi.le)
  have hq := sub_pos.mpr (freq_lt (hi.trans_le hj))
  have hf := freq_pos i
  have hg := freq_pos j
  have hn := freq_pos N
  have h₁ : (w N - w i) * freq i ≤ w i * (freq N - freq i) := by
    rw [← w_sq i, ← w_sq N]
    linarith only [mul_nonneg (mul_nonneg hw.le hh.le) hp]
  have h₂ : (freq N-freq i)*freq j ≤ freq N*(freq j-freq i) := by
    linarith only [mul_le_mul_of_nonneg_left (freq_mono hj) hf.le]
  have h₃ : ((w N - w i)*freq i)*freq j ≤ w i * freq N * (freq j-freq i) := by
    refine (mul_le_mul_of_nonneg_right h₁ hg.le).trans ?_
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h₂ hw.le
  rw [μ, ← mul_div_assoc,div_le_iff₀ (by positivity)]
  have h₄ := mul_le_mul h₃ (show freq j ≤ 2*(freq j+freq i) by linarith only [hf,hg])
    hg.le (by positivity)
  linarith only [h₄]

theorem coeff_bounds (hi : i < N) (hj : N ≤ j) :
    0 ≤ pN i N j ∧ pN i N j ≤ qN i N j ∧ qN i N j ≤ w i ∧
    qN i N j * freq j ≤ w i * freq N := by
  have hm := μ_nonneg hi hj
  have hq : qN i N j * freq j ≤ w i * freq N := by
    rw [qN,mul_right_comm, ← sq]
    exact μ_bound hi hj
  refine ⟨mul_nonneg (freq_pos _).le hm,
    mul_le_mul_of_nonneg_right (freq_mono (hi.le.trans hj)) hm,?_,hq⟩
  exact (mul_le_mul_iff_of_pos_right (freq_pos j)).mp
    (hq.trans (mul_le_mul_of_nonneg_left (freq_mono hj) (w_pos i).le))

theorem cancelA (hi : i < N) (hj : N ≤ j) :
    2 * (qN i N j * freq j - pN i N j * freq i) = (w N-w i)*freq i := by
  have hq := sub_pos.mpr (freq_lt (hi.trans_le hj))
  have hf := freq_pos i
  have hg := freq_pos j
  unfold qN pN μ
  field_simp
  ring

theorem cancelB (i N j : ℕ) : qN i N j * freq i = pN i N j * freq j := by
  unfold qN pN
  ring

def core (X : Flow) (i N j : ℕ) (t : ℝ) :=
  pN i N j * (a X N i t * a X N j t) +
    qN i N j * (invC X N t * (b X i t * b X j t))

def coreErr (X : Flow) (i N j : ℕ) (t : ℝ) :=
  pN i N j * (errA X N i t * a X N j t + a X N i t * errA X N j t) +
  qN i N j * (dInvC X N t * (b X i t * b X j t) +
    invC X N t * (errB X N i t * b X j t + b X i t * errB X N j t))

def osc (X : Flow) (i N j : ℕ) (t : ℝ) := invR X N t * core X i N j t

def oscErr (X : Flow) (i N j : ℕ) (t : ℝ) :=
  dInvR X N t * core X i N j t + invR X N t * coreErr X i N j t

theorem core_deriv (h : X.Valid T) (ht : t ∈ Ico 0 T) (hi : i < N) (hj : N ≤ j) :
    HasDerivWithinAt (core X i N j)
      ((w N-w i)*z X i t*a X N j t + coreErr X i N j t) (Ici 0) t := by
  have h₁ := ((a_deriv h ht N i).fun_mul (a_deriv h ht N j)).const_mul (pN i N j)
  have h₂ := ((invC_deriv h ht N).fun_mul
    ((b_deriv h ht N i).fun_mul (b_deriv h ht N j))).const_mul (qN i N j)
  apply (h₁.fun_add h₂).congr_deriv
  have hc : invC X N t * c X N t = 1 := inv_mul_cancel₀ (c_pos ..).ne'
  have hci := congrArg (fun x : ℝ => x * (qN i N j * 2 * (freq i * a X N i t * b X j t +
    freq j * b X i t * a X N j t))) hc
  have h₄ := congrArg (fun x : ℝ => x * (b X i t * a X N j t)) (cancelA hi hj)
  have h₅ := congrArg (fun x : ℝ => x * (a X N i t * b X j t)) (cancelB i N j)
  unfold coreErr z
  linarith only [hci,h₄,h₅]

theorem osc_deriv (h : X.Valid T) (ht : t ∈ Ico 0 T) (hi : i < N) (hj : N ≤ j) :
    HasDerivWithinAt (osc X i N j)
      (invR X N t * (w N-w i)*z X i t*a X N j t + oscErr X i N j t) (Ici 0) t := by
  apply ((invR_deriv h ht N).fun_mul (core_deriv h ht hi hj)).congr_deriv
  unfold oscErr
  ring

#print axioms coeff_bounds
#print axioms osc_deriv

end Kirchhoff.Sharp.Prefix.Tail

/-!
## Absolute estimates for interactions across the cutoff

In the error at a high frequency j the multiplier is kept with
the derivative. The product of multiplier and frequency is
bounded by the cutoff times the lower weight.
-/

namespace Kirchhoff.Sharp.Prefix.Tail

open Real Set Filter Finset Necessary
open scoped Topology

variable {X : Flow} {T t : ℝ} {i j N L : ℕ}

private theorem prod {x y A B : ℝ} (h : |x| ≤ A) (k : |y| ≤ B) :
    |x*y| ≤ A*B := by
  rw [abs_mul]
  exact mul_le_mul h k (abs_nonneg _) ((abs_nonneg _).trans h)

private theorem add {x y A B : ℝ} (h : |x| ≤ A) (k : |y| ≤ B) :
    |x+y| ≤ A+B := (abs_add_le ..).trans (add_le_add h k)

theorem core_le (X : Flow) (t : ℝ) (hi : i < N) (hj : N ≤ j) :
    |core X i N j t| ≤ 2 * (w i * X.e i t * X.e j t) := by
  obtain ⟨hp,hpq,hq,_⟩ := coeff_bounds hi hj
  have h₁ := prod ((abs_of_nonneg hp).le.trans (hpq.trans hq))
    (prod (abs_a X N i t) (abs_a X N j t))
  have h₂ := prod ((abs_of_nonneg (hp.trans hpq)).le.trans hq)
    (prod (invC_le X N t) (prod (abs_b X i t) (abs_b X j t)))
  exact (add h₁ h₂).trans_eq (by ring)

theorem osc_le (X : Flow) (t : ℝ) (hi : i < N) (hj : N ≤ j) :
    |osc X i N j t| ≤ 2 * (w i * X.e i t * X.e j t) :=
  (prod (invR_le X N t) (core_le X t hi hj)).trans_eq (one_mul _)

namespace Bounds

theorem dInvC_le (h : Bounds X t) (N : ℕ) :
    |dInvC X N t| ≤ w N * Y X N t := by
  simpa only [dInvC,cap_dc (le_refl N),cap_c (le_refl N)] using (h.capped N).dInvC_le N

theorem dInvR_le (h : Bounds X t) (N : ℕ) :
    |dInvR X N t| ≤ w N * Y X N t := by
  simpa only [dInvR,root,cap_dc (le_refl N),cap_c (le_refl N)] using
    (h.capped N).dInvR_le N

variable {m : ℝ} {k : ℕ}

theorem scaled_gap (h : Bounds X t) (hk : m * freq k ≤ w i * freq N) :
    m * freq k * gap X N t ≤ w i * (w N * Y X N t) := by
  refine (mul_le_mul_of_nonneg_right hk (h.strain N)).trans ?_
  rw [← w_mul N,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h.gap_le (le_refl N)) (w_pos N).le) (w_pos i).le

theorem scaled_errA (h : Bounds X t) (hm : 0 ≤ m) (hm' : m ≤ w i)
    (hk : m * freq k ≤ w i * freq N) :
    |m * errA X N k t| ≤ 2 * (w i * (w N * Y X N t) * X.e k t) := by
  have he := X.e_nonneg k t
  have hg := ((abs_of_nonneg (g_nonneg X N k t)).le.trans (g_le ..)).trans
    ((le_add_of_nonneg_right (s_nonneg X k t)).trans_eq (e_eq X k t).symm)
  rw [errA,abs_mul,abs_of_nonneg hm,abs_div,abs_neg,abs_of_pos (c_pos ..)]
  apply (mul_le_mul_of_nonneg_left (div_le_self (abs_nonneg _) (c_ge ..)) hm).trans
  apply (mul_le_mul_of_nonneg_left (abs_add_le ..) hm).trans
  rw [mul_add,two_mul]
  refine add_le_add ?_ ?_
  · rw [abs_mul,abs_of_nonneg (h.strain N)]
    have ha := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (abs_z X k t) (h.strain N)) hm
    linarith only [ha,mul_le_mul_of_nonneg_right (h.scaled_gap hk) he]
  rw [← abs_of_nonneg hm, ← abs_mul]
  exact (prod ((abs_of_nonneg hm).le.trans hm') (prod (h.abs_dc N) hg)).trans_eq (by ring)

theorem scaled_errB (h : Bounds X t) (hm : 0 ≤ m) (hk : m * freq k ≤ w i * freq N) :
    |m * errB X N k t| ≤ 2 * (w i * (w N * Y X N t) * X.e k t) := by
  have h₁ := mul_nonneg (freq_pos k).le (h.strain N)
  rw [abs_mul,abs_of_nonneg hm,errB,abs_neg,abs_of_nonneg
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h₁) (s_nonneg ..))]
  have h₂ := mul_le_mul (h.scaled_gap hk) (s_le X k t) (s_nonneg ..)
    (mul_nonneg (w_pos _).le (mul_nonneg (w_pos _).le (h.nonnegY _)))
  linarith only [h₂]

theorem coreErr_le (h : Bounds X t) (hi : i < N) (hj : N ≤ j) :
    |coreErr X i N j t| ≤ 9 * Y X N t * (w i * X.e i t) * (w N * X.e j t) := by
  obtain ⟨hp,hpq,hq,hq'⟩ := coeff_bounds hi hj
  have h₁ := (mul_le_mul_of_nonneg_right hpq (freq_pos j).le).trans hq'
  have h₂ := (mul_le_mul_of_nonneg_left (freq_mono (hi.le.trans hj)) hp).trans h₁
  have h₃ := (mul_le_mul_of_nonneg_left (freq_mono (hi.le.trans hj)) (hp.trans hpq)).trans hq'
  have h₄ := add
    (prod (h.scaled_errA hp (hpq.trans hq) h₂) (abs_a X N j t))
    (prod (abs_a X N i t) (h.scaled_errA hp (hpq.trans hq) h₁))
  have h₅ := prod ((abs_of_nonneg (hp.trans hpq)).le.trans hq)
    (prod (h.dInvC_le N) (prod (abs_b X i t) (abs_b X j t)))
  have h₆ := prod (invC_le X N t) (add
    (prod (h.scaled_errB (hp.trans hpq) h₃) (abs_b X j t))
    (prod (abs_b X i t) (h.scaled_errB (hp.trans hpq) hq')))
  have hs := add h₄ (add h₅ h₆)
  refine le_trans ?_ (hs.trans_eq (by ring))
  exact le_of_eq (congrArg abs (by unfold coreErr; ring))

theorem oscErr_le (h : Bounds X t) (hi : i < N) (hj : N ≤ j) :
    |oscErr X i N j t| ≤ 11 * Y X N t * (w i * X.e i t) * (w N * X.e j t) :=
  (add (prod (h.dInvR_le N) (core_le X t hi hj))
    (prod (invR_le X N t) (h.coreErr_le hi hj))).trans_eq (by ring)

end Bounds

#print axioms osc_le
#print axioms Bounds.oscErr_le

end Kirchhoff.Sharp.Prefix.Tail
