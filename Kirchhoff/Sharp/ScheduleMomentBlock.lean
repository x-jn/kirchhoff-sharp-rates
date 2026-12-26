module

public import Kirchhoff.Sharp.ScheduleIterScale
public import Kirchhoff.Sharp.FarGeometric
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-!
# A counting estimate for the linear relative-tail condition

The blocks below are intervals of labels l indexed by a later generation j.
Each label in the block satisfies a^l ≤ max(exp K, j). A sum over these
blocks raises the logarithmic depth of a moment by one.
-/

noncomputable section
namespace Kirchhoff.Sharp.Schedule.Moments

open Real Gevrey Filter Finset
open scoped Topology

variable {a K : ℝ} {S : Shift}

theorem tail_uniform (ha : 1 < a) (h : S.Good a) (T : ℝ) :
    ∃ C ≥ 1, ∀ l : ℕ, ∀ s : Finset ℕ, (∀ j ∈ s, a^l ≤ max T (j:ℝ)) →
      (∑ j ∈ s, S.w j) ≤ C * S.w l := by
  obtain ⟨B,_,hb⟩ := h.relativeTail ha 1 zero_lt_one
  have ht := S.sums.tendsto_atTop_zero.const_mul B
  rw [mul_zero] at ht
  have hg : Tendsto (fun l : ℕ => a^l) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt ha
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((ht.eventually_le_const zero_lt_one).and
    (hg.eventually (eventually_gt_atTop T)))
  let C := max 1 ((∑' j, S.w j) / S.w N)
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨C,hC,?_⟩
  intro l s hs
  rcases le_total N l with hl | hl
  · obtain ⟨hB, hT⟩ := hN l hl
    obtain ⟨m,hm,hms⟩ := hb l
    have hm' : (m:ℝ) ≤ a^l := by
      rw [mul_left_comm] at hm
      exact hm.trans (mul_le_of_le_one_right (pow_nonneg (zero_lt_one.trans ha).le _) hB)
    have hsub (j : ℕ) (hj : j ∈ s) : m ≤ j :=
      (Nat.cast_le (α := ℝ)).mp (hm'.trans ((le_max_iff.mp (hs j hj)).resolve_left hT.not_ge))
    exact (hms s hsub).trans (mul_le_mul_of_nonneg_right hC (S.positive _).le)
  · apply (S.sums.sum_le_tsum s (fun j _ => (S.positive j).le)).trans
    apply ((div_le_iff₀ (S.positive N)).mp
      (show (∑' j, S.w j) / S.w N ≤ C from le_max_right _ _)).trans
    exact mul_le_mul_of_nonneg_left (S.decreasing hl) (zero_le_one.trans hC)

def start (K : ℝ) (j : ℕ) : ℕ := ⌈logFloor j / K⌉₊
def block (K : ℝ) (j : ℕ) : Finset ℕ := Icc (start K j) (2 * start K j)

theorem block_allowed (ha : 1 < a) (hK : 1 ≤ K) (hs : 4 * log a ≤ K)
    {j l : ℕ} (hl : l ∈ block K j) : a^l ≤ max (exp K) (j:ℝ) := by
  let Y := log (max (exp K) (j:ℝ))
  have ha₀ := zero_lt_one.trans ha
  have hK₀ := zero_lt_one.trans_le hK
  have hp := (exp_pos K).trans_le (le_max_left _ (j:ℝ))
  have h₁ : K ≤ Y := (Real.le_log_iff_exp_le hp).mpr (le_max_left _ _)
  have h₂ : logFloor j ≤ Y :=
    Real.log_le_log ((exp_pos 1).trans_le (le_max_left _ _))
      (max_le_max (Real.exp_le_exp.mpr hK) le_rfl)
  have hd : (start K j : ℝ) < logFloor j / K + 1 :=
    Nat.ceil_lt_add_one (div_pos (logFloor_pos _) hK₀).le
  have hmul := mul_le_mul_of_nonneg_right hd.le hK₀.le
  rw [add_mul, div_mul_cancel₀ _ hK₀.ne', one_mul] at hmul
  have hc : (l:ℝ) ≤ 2 * (start K j : ℝ) := by
    exact_mod_cast (Finset.mem_Icc.mp hl).2
  rw [← Real.log_le_log_iff (pow_pos ha₀ l) hp, Real.log_pow]
  change (l:ℝ) * log a ≤ Y
  linarith only [h₁,h₂,hmul,mul_le_mul_of_nonneg_right hc (Real.log_pos ha).le,
    mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) (start K j))]

theorem product_pos (n : ℕ) (x : ℝ) : 0 < iterFactor 1 n x := by
  cases n with
  | zero => simp [iterFactor]
  | succ n =>
    rw [iterFactor]
    exact mul_pos (logFloor_pos _) (iterFactor_pos (logFloor_pos _) _ _)

theorem block_cost (hK : 1 ≤ K) (n j : ℕ) :
    iterFactor 1 (n+1) j ≤ K ^ (1+(n:ℝ)) * ∑ l ∈ block K j, iterFactor 1 n l := by
  have hK₀ := zero_lt_one.trans_le hK
  have hs : 0 < (start K j : ℝ) :=
    (div_pos (logFloor_pos _) hK₀).trans_le (Nat.le_ceil _)
  have he : logFloor j ≤ K * (start K j : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hK₀).mp (Nat.le_ceil _)
  have hc : (start K j : ℝ) ≤ ((block K j).card : ℝ) := by
    apply Nat.cast_le.mpr
    rw [block, Nat.card_Icc]
    omega
  rw [iterFactor]
  apply (iter_den_scale le_rfl n hK hs (logFloor_pos _) he).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ((block K j).card : ℝ) * iterFactor 1 n (start K j) :=
      mul_le_mul_of_nonneg_right hc (product_pos n _).le
    _ = ∑ _l ∈ block K j, iterFactor 1 n (start K j) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum fun l hl => iterFactor_mono le_rfl n hs
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hl).1)

end Kirchhoff.Sharp.Schedule.Moments

