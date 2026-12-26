module

public import Kirchhoff.Gevrey.Averaging

@[expose] public section

/-!
# Averaging over blocks of successive returns

The same reference stiffness is used throughout a block. The primitive of
its difference from the varying coefficient is continued through all joins.
Its final value is a signed sum, so discrepancies on different returns can
cancel before the absolute value is taken. Each block costs the square of
its total scaled duration plus the absolute value of that signed sum.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Averaging

open Real Set Finset

/-- Total elapsed time in units of the passive frequency, over a prefix
containing exactly m arcs. Each arc has its own time normalization. -/
def blockTime (U : ℕ → Arc) (m : ℕ) : ℝ :=
  ∑ i ∈ range m, (U i).ρ * (U i).T

/-- The signed integral of the discrepancy, with the same time weights. -/
def blockOffset (U : ℕ → Arc) (b : ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ range m, (U i).ρ * (U i).T * (b - (U i).mean)

/-- The last arc has index n, in accordance with the convention in Chain. -/
def blockCost (M : ℝ) (U : ℕ → Arc) (b : ℝ) (n : ℕ) : ℝ :=
  40 * M ^ 5 * (blockTime U (n+1)) ^ 2 + 4 * M * |blockOffset U b (n+1)|

namespace Block

variable {M b p : ℝ} {U : ℕ → Arc} {n i : ℕ}

def primitive (U : ℕ → Arc) (b : ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  blockOffset U b i + (U i).ρ * (t * (b - (U i).mean) + (U i).primitive t)

theorem initial (U : ℕ → Arc) (b : ℝ) (i : ℕ) :
    primitive U b i 0 = blockOffset U b i := by simp [primitive]

theorem terminal (U : ℕ → Arc) (b : ℝ) (i : ℕ) :
    primitive U b i (U i).T = blockOffset U b (i+1) := by
  simp only [primitive, Arc.primitive_end, add_zero, blockOffset, sum_range_succ, mul_assoc]

theorem deriv_primitive (hv : Arc.Valid M (U i)) (b t : ℝ) :
    HasDerivAt (primitive U b i) ((U i).ρ * (b - (U i).c t)) t := by
  apply (((((hasDerivAt_id' t).mul_const (b - (U i).mean)).fun_add
    (hv.deriv_primitive t)).const_mul (U i).ρ).const_add (blockOffset U b i)).congr_deriv
  ring

theorem time_nonneg (h : Chain M U n) : 0 ≤ blockTime U (n+1) := by
  apply sum_nonneg
  intro k hk
  have hv := h.valid k (Nat.le_of_lt_succ (mem_range.mp hk))
  exact mul_nonneg hv.freq hv.time

theorem prefix_time_le (h : Chain M U n) (hi : i ≤ n) :
    blockTime U (i+1) ≤ blockTime U (n+1) := by
  refine sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hi)) ?_
  intro k hk _
  have hv := h.valid k (Nat.le_of_lt_succ (mem_range.mp hk))
  exact mul_nonneg hv.freq hv.time

theorem offset_le (h : Chain M U n) (hb : Admissible M b) (hi : i ≤ n+1) :
    |blockOffset U b i| ≤ M * blockTime U i := by
  unfold blockOffset blockTime
  rw [Finset.mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
  intro k hk
  have hv := h.valid k (Nat.le_of_lt_succ ((mem_range.mp hk).trans_le hi))
  rw [abs_mul, abs_of_nonneg (mul_nonneg hv.freq hv.time), mul_comm M]
  exact mul_le_mul_of_nonneg_left (hb.diff hv.mean_bounds h.one) (mul_nonneg hv.freq hv.time)

/-- This bound is independent of the number of jumps and the number of
changes in time normalization along the block. -/
theorem primitive_le (h : Chain M U n) (hb : Admissible M b) (hi : i ≤ n)
    {t : ℝ} (ht : t ∈ Icc 0 (U i).T) :
    |primitive U b i t| ≤ M * blockTime U (n+1) := by
  have hv := h.valid i hi
  have hm := zero_lt_one.trans_le h.one
  have hd : ∀ s ∈ Icc 0 (U i).T, HasDerivWithinAt (primitive U b i)
      ((U i).ρ * (b - (U i).c s)) (Icc 0 (U i).T) s :=
    fun s _ => (deriv_primitive hv b s).hasDerivWithinAt
  have hc : ∀ s ∈ Ico 0 (U i).T, ‖(U i).ρ * (b - (U i).c s)‖ ≤ (U i).ρ * M := by
    intro s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hv.freq]
    exact mul_le_mul_of_nonneg_left (hb.diff (hv.bound s ⟨hs.1, hs.2.le⟩) h.one) hv.freq
  have hx := norm_image_sub_le_of_norm_deriv_le_segment' hd hc t ht
  rw [Real.norm_eq_abs, initial, sub_zero] at hx
  calc
    _ = |primitive U b i t - blockOffset U b i + blockOffset U b i| := by rw [sub_add_cancel]
    _ ≤ _ := abs_add_le _ _
    _ ≤ (U i).ρ * M * (U i).T + M * blockTime U i := add_le_add
      (hx.trans (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hv.freq hm.le)))
      (offset_le h hb (Nat.le_succ_of_le hi))
    _ = M * blockTime U (i+1) := by unfold blockTime; rw [sum_range_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (prefix_time_le h hi) hm.le

def action (b p x v : ℝ) : ℝ := energy b x v - 2 * p * (x * v)

theorem size_le (hb : Admissible M b) (hM : 1 ≤ M) (hs : 4 * M * |p| ≤ 1) (x v : ℝ) :
    sizeSq x v ≤ 2 * M * action b p x v := by
  have hm := zero_lt_one.trans_le hM
  have hc : M * (2 * p * (x * v)) ≤ (1/2 : ℝ) * sizeSq x v := by
    calc
      _ ≤ |M * (2 * p * (x * v))| := le_abs_self _
      _ = M * (2 * |p| * |x * v|) := by
        rw [abs_mul, abs_of_pos hm, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      _ ≤ M * (2 * |p| * sizeSq x v) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (cross_le ..) (by positivity)) hm.le
      _ = (4 * M * |p| / 2) * sizeSq x v := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hs]) (sizeSq_nonneg ..)
  unfold action
  linarith only [hc, hb.le_energy hM x v]

private theorem exp_bound {x y r : ℝ} (hx : 0 ≤ x) (hy : |y-x| ≤ r*x) :
    y ≤ exp r * x := by
  calc
    _ ≤ (r+1) * x := by linarith only [(abs_le.mp hy).2]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hx

theorem final_cost (hb : Admissible M b) (hM : 1 ≤ M) (hs : 4 * M * |p| ≤ 1) (x v : ℝ) :
    Distortion (4 * M * |p|) (action b p x v) (energy b x v) := by
  have hm := zero_lt_one.trans_le hM
  have hA := size_le hb hM hs x v
  have hE := hb.energy_nonneg hM x v
  have hA₀ : 0 ≤ action b p x v := by
    by_contra! hneg
    exact (mul_neg_of_pos_of_neg (by positivity : 0 < 2 * M) hneg).not_ge
      ((sizeSq_nonneg x v).trans hA)
  have hΔ : |energy b x v - action b p x v| ≤ 2 * |p| * sizeSq x v := by
    rw [action, sub_sub_cancel, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (cross_le x v) (by positivity)
  constructor
  · apply exp_bound hA₀
    apply (hΔ.trans (mul_le_mul_of_nonneg_left hA (by positivity))).trans_eq
    ring
  · apply exp_bound hE
    rw [abs_sub_comm]
    have hh : sizeSq x v ≤ 2 * M * energy b x v := by
      apply (hb.le_energy hM x v).trans
      exact mul_le_mul_of_nonneg_right (by linarith only [hm]) hE
    apply (hΔ.trans (mul_le_mul_of_nonneg_left hh (by positivity))).trans_eq
    ring

def corrected (U : ℕ → Arc) (b : ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  action b (primitive U b i t) ((U i).x t) ((U i).v t)

def derivative (U : ℕ → Arc) (b : ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  -(2 * (U i).ρ * primitive U b i t * ((U i).v t ^ 2 - (U i).c t * (U i).x t ^ 2))

theorem deriv_corrected (hv : Arc.Valid M (U i)) (b : ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 (U i).T) :
    HasDerivAt (corrected U b i) (derivative U b i t) t := by
  have hx := hv.dx t ht
  have hv' := hv.dv t ht
  apply ((((hx.fun_pow 2).const_mul b).fun_add (hv'.fun_pow 2)).fun_sub
    (((deriv_primitive hv b t).const_mul 2).fun_mul (hx.fun_mul hv'))).congr_deriv
  unfold derivative
  ring

private theorem small_of_le {d : ℝ} (hM : 1 ≤ M) (hp : |p| ≤ M * d)
    (hs : 4 * M ^ 2 * d ≤ 1) : 4 * M * |p| ≤ 1 := by
  have hm := zero_lt_one.trans_le hM
  exact (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 4 * M)).trans
    (by linarith only [hs])

theorem derivative_le (h : Chain M U n) (hb : Admissible M b)
    (hs : 4 * M ^ 2 * blockTime U (n+1) ≤ 1) (hi : i ≤ n)
    {t : ℝ} (ht : t ∈ Icc 0 (U i).T) :
    |derivative U b i t| ≤ 4 * M ^ 3 * blockTime U (n+1) * (U i).ρ * corrected U b i t := by
  have hm := zero_lt_one.trans_le h.one
  have hd := time_nonneg h
  have hv := h.valid i hi
  have hρ := hv.freq
  have hc := hv.bound _ ht
  have hp := primitive_le h hb hi ht
  have hq : |(U i).v t ^ 2 - (U i).c t * (U i).x t ^ 2| ≤ M * (U i).S t := by
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (mul_nonneg (hc.pos h.one).le (sq_nonneg _)), add_comm]
    exact hc.energy_le h.one _ _
  have hy : (U i).S t ≤ 2 * M * corrected U b i t :=
    size_le hb h.one (small_of_le h.one hp hs) _ _
  rw [derivative, abs_neg, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (U i).ρ)]
  calc
    _ ≤ 2 * (U i).ρ * (M * blockTime U (n+1)) * (M * (U i).S t) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hp (by positivity)) hq (abs_nonneg _) (by positivity)
    _ ≤ 2 * (U i).ρ * (M * blockTime U (n+1)) * (M * (2 * M * corrected U b i t)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy hm.le) (by positivity)
    _ = _ := by ring

theorem small (h : Chain M U n) (hb : Admissible M b)
    (hs : 4 * M ^ 2 * blockTime U (n+1) ≤ 1) :
    Distortion (4 * M ^ 3 * blockTime U (n+1) ^ 2 + 4 * M * |blockOffset U b (n+1)|)
      ((U 0).E b 0) ((U n).E b (U n).T) := by
  let r := 4 * M ^ 3 * blockTime U (n+1)
  have ha : ∀ i ≤ n, Distortion (r * ((U i).ρ * (U i).T))
      (corrected U b i 0) (corrected U b i (U i).T) := by
    intro i hi
    have hv := h.valid i hi
    rw [← mul_assoc]
    simpa only [sub_zero] using Distortion.of_deriv (Y := corrected U b i)
      (Z := derivative U b i) (r := r * (U i).ρ) hv.time
      (fun _ ht => deriv_corrected hv b ht) (fun _ ht => derivative_le h hb hs hi ht)
  have hj : ∀ i < n, Distortion 0 (corrected U b i (U i).T) (corrected U b (i+1) 0) := by
    intro i hi
    unfold corrected
    rw [terminal, initial, (h.join i hi).1, (h.join i hi).2]
    exact Distortion.refl _
  have hc := Distortion.chain (w := fun _ => 0) ha hj
  rw [sum_const_zero, add_zero, ← Finset.mul_sum] at hc
  change Distortion (r * blockTime U (n+1)) _ _ at hc
  rw [show r * blockTime U (n+1) = 4 * M ^ 3 * blockTime U (n+1) ^ 2 by unfold r; ring] at hc
  have hz : corrected U b 0 0 = (U 0).E b 0 := by
    simp [corrected, initial, blockOffset, action, Arc.E]
  rw [hz] at hc
  refine hc.trans ?_
  rw [corrected, terminal]
  exact final_cost hb h.one (small_of_le h.one (offset_le h hb le_rfl) hs) _ _

private theorem large_cost {d : ℝ} (hM : 1 ≤ M) (hd : 0 ≤ d) (hs : 1 ≤ 4 * M ^ 2 * d) :
    M + 2 * M * d + M ≤ 40 * M ^ 5 * d ^ 2 := by
  have hm := zero_lt_one.trans_le hM
  have hh : 1 ≤ 16 * M ^ 4 * d ^ 2 := by
    linarith only [mul_le_mul hs hs zero_le_one (by positivity)]
  have hh' : d ≤ 4 * M ^ 4 * d ^ 2 := by
    apply (le_of_eq (one_mul d).symm).trans
    apply (mul_le_mul_of_nonneg_right hs hd).trans
    rw [mul_assoc _ d, ← sq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM (by decide : 2 ≤ 4)) (by positivity))
      (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left hh hm.le, mul_le_mul_of_nonneg_left hh' hm.le]

theorem large (h : Chain M U n) (hb : Admissible M b)
    (hs : 1 ≤ 4 * M ^ 2 * blockTime U (n+1)) :
    Distortion (40 * M ^ 5 * blockTime U (n+1) ^ 2) ((U 0).E b 0) ((U n).E b (U n).T) := by
  have h₀ := hb.size_energy h.one ((U 0).x 0) ((U 0).v 0)
  have h₁ := hb.size_energy h.one ((U n).x (U n).T) ((U n).v (U n).T)
  have hc : crudeCost M U n = 2 * M * blockTime U (n+1) := by
    unfold crudeCost blockTime
    rw [Finset.mul_sum]
    exact sum_congr rfl fun _ _ => mul_assoc _ _ _
  apply ((h₀.symm.trans h.raw).trans h₁).mono (hb.energy_nonneg h.one _ _)
    (hb.energy_nonneg h.one _ _)
  rw [hc]
  exact large_cost h.one (time_nonneg h) hs

end Block

/-- Signed cancellation on a whole block. No smallness condition on the
duration and no compatibility of adjacent coefficients are required. -/
theorem Chain.block {M b : ℝ} {U : ℕ → Arc} {n : ℕ} (h : Chain M U n) (hb : Admissible M b) :
    Distortion (blockCost M U b n) ((U 0).E b 0) ((U n).E b (U n).T) := by
  have hm := zero_lt_one.trans_le h.one
  unfold blockCost
  rcases le_total (4 * M ^ 2 * blockTime U (n+1)) 1 with hs | hs
  · apply (Block.small h hb hs).mono (hb.energy_nonneg h.one _ _) (hb.energy_nonneg h.one _ _)
    refine add_le_add ?_ le_rfl
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact mul_le_mul (by norm_num : (4:ℝ) ≤ 40)
      (pow_le_pow_right₀ h.one (by decide : 3 ≤ 5)) (by positivity) (by positivity)
  · exact (Block.large h hb hs).mono (hb.energy_nonneg h.one _ _) (hb.energy_nonneg h.one _ _)
      (le_add_of_nonneg_right (by positivity))

section Product

variable {M : ℝ} {U : ℕ → ℕ → Arc} {N : ℕ} {n : ℕ → ℕ} {B : ℕ → ℝ}

/-- The only change of energy between two blocks is the reference stiffness.
The jump condition also covers simultaneous changes of coordinate signs. -/
theorem block_product (h : ∀ j ≤ N, Chain M (U j) (n j))
    (hj : ∀ j < N, ∀ b, (U j (n j)).E b (U j (n j)).T = (U (j+1) 0).E b 0)
    (hb : ∀ j ≤ N, Admissible M (B j)) :
    Distortion (2 * M + ((∑ j ∈ range (N+1), blockCost M (U j) (B j) (n j)) +
      M * variation B N)) ((U 0 0).S 0) ((U N (n N)).S (U N (n N)).T) := by
  have hM := (h 0 (Nat.zero_le _)).one
  have ha : ∀ j ≤ N, Distortion (blockCost M (U j) (B j) (n j))
      ((U j 0).E (B j) 0) ((U j (n j)).E (B j) (U j (n j)).T) :=
    fun j hj' => (h j hj').block (hb j hj')
  have he : ∀ j < N, Distortion (M * |B (j+1) - B j|)
      ((U j (n j)).E (B j) (U j (n j)).T) ((U (j+1) 0).E (B (j+1)) 0) := by
    intro j hj'
    rw [hj j hj' (B j)]
    exact (hb j hj'.le).jump (hb (j+1) hj') hM _ _
  have ht := Distortion.chain ha he
  rw [← Finset.mul_sum] at ht
  have h₀ := (hb 0 (Nat.zero_le N)).size_energy hM ((U 0 0).x 0) ((U 0 0).v 0)
  have h₁ := (hb N le_rfl).size_energy hM ((U N (n N)).x (U N (n N)).T)
    ((U N (n N)).v (U N (n N)).T)
  unfold variation
  rw [show ∀ r : ℝ, 2 * M + r = M + r + M from fun r => by ring]
  exact (h₀.trans ht).trans h₁.symm

/-- A bounded sum of signed errors and bounded variation of the block
means leave only a sum of squares of the scaled block durations. -/
theorem block_product_le {D E V : ℝ} (h : ∀ j ≤ N, Chain M (U j) (n j))
    (hj : ∀ j < N, ∀ b, (U j (n j)).E b (U j (n j)).T = (U (j+1) 0).E b 0)
    (hb : ∀ j ≤ N, Admissible M (B j))
    (hd : (∑ j ∈ range (N+1), (blockTime (U j) (n j + 1)) ^ 2) ≤ D)
    (he : (∑ j ∈ range (N+1), |blockOffset (U j) (B j) (n j + 1)|) ≤ E)
    (hv : variation B N ≤ V) :
    Distortion (2 * M + (40 * M ^ 5 * D + 4 * M * E + M * V))
      ((U 0 0).S 0) ((U N (n N)).S (U N (n N)).T) := by
  have hm := zero_lt_one.trans_le (h 0 (Nat.zero_le N)).one
  apply (block_product h hj hb).mono (sizeSq_nonneg _ _) (sizeSq_nonneg _ _)
  unfold blockCost
  rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  exact add_le_add le_rfl (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hd (by positivity))
    (mul_le_mul_of_nonneg_left he (by positivity)))
    (mul_le_mul_of_nonneg_left hv hm.le))

end Product

end Kirchhoff.Gevrey.Averaging

#print axioms Kirchhoff.Gevrey.Averaging.Chain.block
#print axioms Kirchhoff.Gevrey.Averaging.block_product_le
