module

public import Kirchhoff.Sharp.InverseIterBoundary
public import Kirchhoff.Sharp.InverseDoubleNecessary

@[expose] public section

/-!
# The exponential grid reads the iterated-logarithmic weight exactly

Choosing base e turns a real cutoff into the integer argument of the
wait. Omitting a finite prefix makes the primitive formula valid at
every remaining grid point.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Filter
open scoped Topology

variable {n N : ℕ} {q κ : ℝ}

theorem iter_grid_shift (hN : 1 ≤ N) (q : ℝ) (n : ℕ) :
    (fun j : ℕ => iterWeight q n ((exp 1)^(j+N)) / (exp 1)^(j+N)) = iterWait N q n := by
  funext j
  have he : 1 < exp 1 := one_lt_exp_iff.mpr zero_lt_one
  have h : exp 1 ≤ (exp 1)^(j+N) := le_self_pow₀ he.le
    (by omega : j+N ≠ 0)
  rw [iterWeight, logFloor_eq h, log_pow, log_exp, mul_one, div_right_comm,
    div_self (by positivity), Nat.cast_add, add_comm (j:ℝ), iterWait]

theorem iter_grid_summable :
    Summable (fun j : ℕ => iterWeight q n ((exp 1)^j) / (exp 1)^j) ↔ 1 < q := by
  obtain ⟨N, hN⟩ := exists_nat_gt (tower n)
  have hn : 1 ≤ N := by exact_mod_cast (one_le_tower n).trans hN.le
  rw [← summable_nat_add_iff N, iter_grid_shift hn, iterWait_summable_iff hN]

theorem iter_grid_profile (hq : 1 < q) (hκ : 0 < κ) (n : ℕ) :
    Comparable atTop (fun j => κ * gridTail (iterWeight q n) (exp 1) j)
      (fun j : ℕ => (logFloor^[n] (0 + (j:ℝ))) ^ (1-q)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (tower n)
  have hn : 1 ≤ N := by exact_mod_cast (one_le_tower n).trans hN.le
  obtain ⟨_, c, hc, C, hC, ht⟩ := iterWait_tail hN hq
  refine ⟨κ*c, by positivity, κ*C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop N] with j hj
  have hgrid : gridTail (iterWeight q n) (exp 1) j =
      ∑' k : ℕ, iterWait N q n (j-N+k) := by
    apply tsum_congr
    intro k
    have h := congrFun (iter_grid_shift hn q n) (j-N+k)
    simpa only [show j-N+k+N = k+j by omega] using h
  have hcast : (↑N:ℝ) + ↑(j-N) = ↑j := by rw [Nat.cast_sub hj]; ring
  have hh := ht (j-N)
  rw [hcast] at hh
  rw [zero_add, hgrid, mul_assoc, mul_assoc κ]
  exact ⟨mul_le_mul_of_nonneg_left hh.1 hκ.le, mul_le_mul_of_nonneg_left hh.2 hκ.le⟩

#print axioms iter_grid_summable
#print axioms iter_grid_profile

end Kirchhoff.Sharp
