module

public import Kirchhoff.Sharp.AsymptoticPrefixFull

@[expose] public section

noncomputable section

/-!
# Finite differences of omitted energy

The energy omitted at the first frequency outside the prefix includes
the nonlinear cross term. Differences between two cutoffs allow all
comparisons to use finite sums only.
-/

namespace Kirchhoff.Sharp.Prefix.Tail

open Real Set Filter Finset Necessary
open scoped Topology

variable {X : Flow} {T t : ℝ} {i j N L : ℕ}

def H (X : Flow) (N : ℕ) (t : ℝ) :=
  Truncation.H N X.E (Truncation.x X t) (Truncation.v X t)

def D (X : Flow) (N : ℕ) (t : ℝ) := H X N t / c X N t

def Y (X : Flow) (N : ℕ) (t : ℝ) := moment X N t + w N * H X N t

def window (N L : ℕ) : Finset ℕ := range L \ range N

theorem mem_window {n : ℕ} : n ∈ window N L ↔ N ≤ n ∧ n < L := by
  simp only [window,Finset.mem_sdiff,Finset.mem_range,not_lt,and_comm]

theorem H_eq (X : Flow) (N : ℕ) (t : ℝ) :
    H X N t = X.E - (∑ i ∈ range N, X.e i t) - (c X N t - 1)^2/2 := by
  simp only [H,Truncation.H,Escape.cutEnergy,c,Truncation.v,e_eq,s,
    sum_add_distrib,Truncation.S]
  ring

theorem H_le (X : Flow) (N : ℕ) (t : ℝ) : H X N t ≤ X.E := by
  rw [H_eq]
  exact (sub_le_self _ (by positivity)).trans (sub_le_self _
    (sum_nonneg fun i _ => X.e_nonneg i t))

theorem H_deriv (h : X.Valid T) (ht : t ∈ Ico 0 T) (N : ℕ) :
    HasDerivWithinAt (H X N) (gap X N t * dc X N t) (Ici 0) t :=
  Truncation.H_deriv h ht N

theorem c_window (X : Flow) (t : ℝ) (h : N ≤ L) :
    (∑ j ∈ window N L, s X j t) = c X L t - c X N t := by
  have hi := sum_sdiff (range_mono h) (f := fun j => s X j t)
  change (∑ j ∈ window N L, s X j t) =
    (1 + ∑ j ∈ range L, s X j t) - (1 + ∑ j ∈ range N, s X j t)
  unfold window
  linarith only [hi]

theorem H_window (X : Flow) (t : ℝ) (h : N ≤ L) :
    H X N t - H X L t = (∑ j ∈ window N L, X.e j t) +
      (c X N t-1)*(c X L t-c X N t) + (c X L t-c X N t)^2/2 := by
  have hi := sum_sdiff (range_mono h) (f := fun j => X.e j t)
  rw [H_eq,H_eq,window]
  linarith only [hi]

theorem a_window (X : Flow) (t : ℝ) (h : N ≤ L) :
    D X N t - 2 * gap X N t - (∑ j ∈ window N L, a X N j t) =
      (H X L t + (c X L t-c X N t)^2/2) / c X N t - 2 * gap X L t := by
  have hi (j : ℕ) : a X N j t * c X N t =
      X.e j t - (1+c X N t)*s X j t := by
    rw [a,g,e_eq,sub_mul,div_mul_cancel₀ _ (c_pos ..).ne']
    ring
  have hc := c_pos X N t
  apply (mul_right_cancel₀ hc.ne')
  rw [sub_mul,sub_mul,sub_mul,D,div_mul_cancel₀ _ hc.ne',div_mul_cancel₀ _ hc.ne',
    sum_mul]
  simp only [hi,sum_sub_distrib, ← mul_sum,c_window X t h,gap]
  linarith only [H_window X t h]

structure Bounds (X : Flow) (t : ℝ) : Prop where
  strain : ∀ N, 0 ≤ gap X N t
  energy : ∀ N, gap X N t ≤ H X N t

theorem bounds (h : X.Valid T) (hs : Truncation.Compatible X T) (ht : t ∈ Ico 0 T) :
    Bounds X t := by
  refine ⟨fun N => ?_,Truncation.strain_tail_le h hs ht⟩
  unfold gap c
  linarith only [Truncation.S_le hs ht N]

namespace Bounds

theorem nonneg (h : Bounds X t) (N : ℕ) : 0 ≤ H X N t :=
  (h.strain N).trans (h.energy N)

theorem nonnegY (h : Bounds X t) (N : ℕ) : 0 ≤ Y X N t :=
  add_nonneg (moment_nonneg ..) (mul_nonneg (w_pos _).le (h.nonneg _))

theorem moment_le (h : Bounds X t) (N : ℕ) : moment X N t ≤ Y X N t :=
  le_add_of_nonneg_right (mul_nonneg (w_pos _).le (h.nonneg _))

theorem charge_le (X : Flow) (N : ℕ) (t : ℝ) : w N * H X N t ≤ Y X N t :=
  le_add_of_nonneg_left (moment_nonneg ..)

theorem outside (h : Bounds X t) (hn : N ≤ L) :
    (∑ j ∈ window N L, X.e j t) ≤ H X N t := by
  have hc : c X N t ≤ c X L t := c_mono X t hn
  linarith only [h.nonneg L,H_window X t hn,
    mul_nonneg (sub_nonneg.mpr (c_ge X N t)) (sub_nonneg.mpr hc),
    sq_nonneg (c X L t - c X N t)]

theorem abs_window (h : Bounds X t) (hn : N ≤ L) :
    |D X N t - 2 * gap X N t - (∑ j ∈ window N L, a X N j t)| ≤
      H X N t^2 + 3 * H X L t := by
  rw [a_window X t hn]
  have hc : c X N t ≤ c X L t := c_mono X t hn
  have hd : c X L t - c X N t ≤ H X N t := by
    have hl := h.strain L
    have hh := h.energy N
    unfold gap at hl hh
    linarith only [hl,hh]
  have hh := h.nonneg L
  have ha : 0 ≤ H X L t + (c X L t-c X N t)^2/2 := by positivity
  apply (abs_sub ..).trans
  rw [abs_of_nonneg (div_nonneg ha (c_pos ..).le),
      abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (h.strain L))]
  linarith only [div_le_self ha (c_ge X N t),pow_le_pow_left₀ (sub_nonneg.mpr hc) hd 2,
    h.energy L,sq_nonneg (H X N t)]

end Bounds

#print axioms H_window
#print axioms a_window
#print axioms Bounds.abs_window

end Kirchhoff.Sharp.Prefix.Tail

/-!
## Estimating the low-frequency residual by a capped moment

For algebraic estimates only, represent the omitted strain and
energy at one frequency. The lower modes and full coefficient
remain unchanged. This auxiliary array is never differentiated.
-/

namespace Kirchhoff.Sharp.Prefix.Tail

open Real Set Filter Finset Necessary
open scoped Topology

variable {X : Flow} {T t : ℝ} {i j N L : ℕ}

def cap (X : Flow) (N : ℕ) : Flow :=
  { X with
    q := fun i r => if i < N then X.q i r else
      if i = N then √(gap X N r) / freq N else 0
    p := fun i r => if i < N then X.p i r else
      if i = N then √(H X N r - gap X N r) else 0 }

theorem cap_p (hi : i < N) : (cap X N).p i t = X.p i t := by simp [cap,hi]

theorem cap_s (hi : i < N) : s (cap X N) i t = s X i t := by
  simp [s,Truncation.x,cap,hi]

theorem cap_b (hi : i < N) : b (cap X N) i t = b X i t := by
  simp [b,Truncation.x,cap,hi]

theorem cap_z (hi : i < N) : z (cap X N) i t = z X i t := by rw [z,z,cap_b hi]

theorem cap_e (hi : i < N) : (cap X N).e i t = X.e i t := by
  rw [e_eq,e_eq,cap_s hi,cap_p hi]

theorem cap_dc (hi : i ≤ N) : dc (cap X N) i t = dc X i t :=
  sum_congr rfl fun _ hj => cap_z ((mem_range.mp hj).trans_le hi)

theorem cap_c (hi : i ≤ N) : c (cap X N) i t = c X i t :=
  congrArg (fun x : ℝ => 1+x) (sum_congr (s₁ := range i) rfl
    (fun _ hj => cap_s (X := X) (t := t) ((mem_range.mp hj).trans_le hi)))

theorem cap_gap (hi : i ≤ N) : gap (cap X N) i t = gap X i t := by
  rw [gap,gap,cap_c hi]
  rfl

theorem cap_row (hi : i < N) : rowErr (cap X N) i t = rowErr X i t := by
  rw [rowErr,rowErr]
  congr 1
  · simp only [diagonal,root,cap_c hi.le,cap_dc hi.le,cap_s hi]
  refine sum_congr rfl fun j hj => ?_
  have hj' := (mem_range.mp hj).trans hi
  simp only [mismatch,residual,bracket,rem,dInvC,invC,dInvR,invR,errA,errB,root,a,y,g,
    cap_c hi.le,cap_c hj'.le,cap_s hi,cap_s hj',cap_dc hi.le,cap_b hi,cap_b hj',
    cap_p hi,cap_p hj',cap_z hi,cap_z hj',cap_gap hi.le]

namespace Bounds

theorem cap_top_s (h : Bounds X t) (N : ℕ) : s (cap X N) N t = gap X N t := by
  simp only [s,Truncation.x,cap,lt_self_iff_false,↓reduceIte,
    mul_div_cancel₀ _ (freq_pos N).ne',Real.sq_sqrt (h.strain N)]

theorem cap_top_e (h : Bounds X t) (N : ℕ) : (cap X N).e N t = H X N t := by
  rw [e_eq,h.cap_top_s]
  simp only [cap,lt_self_iff_false,↓reduceIte,Real.sq_sqrt (sub_nonneg.mpr (h.energy N)),
    sub_add_cancel]

theorem capped (h : Bounds X t) (N : ℕ) : Control (cap X N) t (Y X N t) := by
  have hs' (n : ℕ) (hn : n ∉ range (N+1)) : s (cap X N) n t = 0 := by
    have hl : N < n := not_lt.mp (mt mem_range.mpr hn)
    simp [s,Truncation.x,cap,hl.not_gt,hl.ne']
  constructor
  · have hh : (∑ n ∈ range (N+1), s (cap X N) n t) = (cap X N).c t - 1 := by
      rw [sum_range_succ,h.cap_top_s,sum_congr (s₁ := range N) rfl
        (fun _ hn => cap_s (X := X) (t := t) (mem_range.mp hn))]
      change _ + (X.c t - (1 + ∑ n ∈ range N, s X n t)) = X.c t - 1
      ring
    rw [← hh]
    exact hasSum_sum_of_ne_finset_zero hs'
  have hh : (∑ n ∈ range (N+1), w n * (cap X N).e n t) = Y X N t := by
    rw [sum_range_succ,h.cap_top_e,Y]
    exact congrArg (fun x : ℝ => x+w N*H X N t) (sum_congr (s₁ := range N) rfl
      (fun n hn => congrArg (w n * ·) (cap_e (X := X) (t := t) (mem_range.mp hn))))
  rw [← hh]
  refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
  have hl : N < n := not_lt.mp (mt mem_range.mpr hn)
  rw [e_eq,hs' n hn]
  simp [cap,hl.not_gt,hl.ne']

theorem low_residual (h : Bounds X t) (N : ℕ) :
    |∑ i ∈ range N, rowErr X i t| ≤ 16 * Y X N t^3 := by
  have hk := h.capped N
  have hi := mul_le_mul_of_nonneg_left (h.moment_le N)
    (by positivity : 0 ≤ 16 * Y X N t^2)
  rw [moment,mul_sum] at hi
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i hn => ?_).trans
    (hi.trans_eq (by ring)))
  have hi' := mem_range.mp hn
  simpa only [cap_row hi',cap_e hi'] using hk.rowErr_le i

theorem gap_le (h : Bounds X t) (hi : i ≤ N) : w i * gap X i t ≤ Y X N t := by
  simpa only [cap_gap hi] using (h.capped N).gap_le i

theorem abs_dc (h : Bounds X t) (N : ℕ) : |dc X N t| ≤ w N * Y X N t := by
  simpa only [cap_dc (le_refl N)] using (h.capped N).abs_dc N

theorem mismatch_le (h : Bounds X t) (hi : i < N) :
    |w i * (z X i t * gap X N t) * ((root X N t)⁻¹ - (root X i t)⁻¹)| ≤
      Y X N t * (w i * X.e i t) * (w N * H X N t) := by
  simpa only [mismatch,root,cap_z hi,h.cap_top_s,cap_c hi.le,cap_c (le_refl N),cap_e hi,
    h.cap_top_e] using (h.capped N).mismatch_le hi.le

end Bounds

#print axioms Bounds.capped
#print axioms Bounds.low_residual

end Kirchhoff.Sharp.Prefix.Tail
