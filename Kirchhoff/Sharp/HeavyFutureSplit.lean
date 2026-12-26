module

public import Kirchhoff.Sharp.HeavyFuture
public import Kirchhoff.Sharp.FarGeometric

@[expose] public section

/-!
# Splitting an arbitrary chronological run at the phase threshold

The phase threshold belongs to the generation scale. Its cut is clipped
to the actual interval of steps. In particular the whole run can belong
to one side. The count estimate includes the connecting steps and
the incoming wait from the next generation.

The count proof adapts Jianuo Xu, Gevrey/MeanTransferTrial,
ce2beb3e420baa4b9fc26f1520cacfe27ef0c743 (CC BY 4.0).
-/

noncomputable section
namespace Kirchhoff.Gevrey.MeanTransfer.Future

open Finset Cascade Trial

variable {a J : ℝ} {X : Shift} {l N first stop : ℕ} {w : ℕ → ℕ}

theorem split_heavy_light (ha : 1 < a) (hfst : first ≤ stop) :
    ∃ mid, first ≤ mid ∧ mid ≤ stop ∧
      (∀ j < N, Path.cut w j < mid → first < mid → 1 ≤ J^2*a^l*X.w j) ∧
      (∀ j < N, mid < Path.cut w (j+1) → mid < stop → J^2*a^l*X.w j ≤ 1) := by
  classical
  by_cases h : ∃ j < N, J^2 * a^l * X.w j ≤ 1
  · let n := Nat.find h
    let m := min stop (max first (Path.cut w n))
    refine ⟨m, le_min hfst (le_max_left ..), min_le_left .., ?_, ?_⟩
    · intro j hj hc hm
      have h₁ : Path.cut w j < Path.cut w n := by unfold m at *; omega
      have h₂ : j < n := (Path.cut_strictMono w).lt_iff_lt.mp h₁
      exact le_of_not_ge fun hle => Nat.find_min h h₂ ⟨hj, hle⟩
    · intro j _ hc hm
      have h₁ : Path.cut w n < Path.cut w (j+1) := by unfold m at *; omega
      have h₂ := Nat.le_of_lt_succ ((Path.cut_strictMono w).lt_iff_lt.mp h₁)
      have ha₀ := zero_lt_one.trans ha
      exact (mul_le_mul_of_nonneg_left (X.decreasing h₂)
        (by positivity : 0 ≤ J^2 * a^l)).trans (Nat.find_spec h).2
  · refine ⟨stop, hfst, le_rfl, ?_, fun _ _ _ hlt => (lt_irrefl _ hlt).elim⟩
    intro j hj _ _
    exact le_of_not_ge fun hle => h ⟨j,hj,hle⟩

/-- Counting all chronological steps only requires growth of the nominal
wait and monotonicity of the duration profile. -/
theorem count_H (ha : 1 < a) (hh : 1 < a * X.d) (hJ : 1 ≤ J)
    (hw : ∀ m ≤ 4*N, (w m:ℝ) ≤ 2 * Path.H a J X (m/4)) :
    (∀ j < N, (Path.count w j:ℝ) ≤ Path.factor a * Path.H a J X j) ∧
      (∀ j, Path.H a J X j ≤ 2 * J^2 * a^j * X.w j) := by
  have ha₀ := zero_lt_one.trans ha
  have low (j : ℕ) : J^2 * a^j * X.w j ≤ Path.H a J X j := Nat.le_ceil _
  have one (j : ℕ) : 1 ≤ J^2 * a^j * X.w j := by
    rw [mul_assoc]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hJ)
      ((one_le_pow₀ hh.le).trans (Shift.geometric_floor ha hh j))
  have up (j : ℕ) : Path.H a J X j ≤ 2 * J^2 * a^j * X.w j := by
    have hce := Nat.ceil_lt_add_one (zero_le_one.trans (one j))
    change (⌈J^2 * a^j * X.w j⌉₊ : ℝ) ≤ _
    linarith only [hce, one j]
  have hnext (j : ℕ) : Path.H a J X (j+1) ≤ 2*a * Path.H a J X j := by
    apply (up _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (low j) (by positivity : 0 ≤ 2*a))
    rw [pow_succ]
    apply le_trans (mul_le_mul_of_nonneg_left (X.decreasing (Nat.le_succ j))
      (by positivity : 0 ≤ 2 * J^2 * (a^j * a)))
    exact le_of_eq (by ring)
  refine ⟨?_, up⟩
  intro j hj
  have h₁ := (one j).trans (low j)
  have h₂ : Path.H a J X j ≤ 2*a * Path.H a J X j :=
    le_mul_of_one_le_left (zero_le_one.trans h₁) (by linarith)
  rw [Path.count_eq, Nat.cast_sum]
  calc
    _ ≤ ∑ _r ∈ range 4, (3+4*a) * Path.H a J X j := by
      apply sum_le_sum
      intro r hr
      have hr' := mem_range.mp hr
      have hm := hw (4*j+r) (by omega)
      rw [show (4*j+r)/4 = j by omega] at hm
      have hm' := hw (4*j+r+1) (by omega)
      have hn : Path.H a J X ((4*j+r+1)/4) ≤ 2*a * Path.H a J X j := by
        rcases (show (4*j+r+1)/4 = j ∨ (4*j+r+1)/4 = j+1 by omega) with h | h
        · rwa [h]
        · rw [h]
          exact hnext j
      rw [length, Nat.cast_add, Nat.cast_add, Nat.cast_one]
      linarith only [hm, hm', hn, h₁]
    _ = _ := by
      rw [sum_const, card_range, nsmul_eq_mul, Path.factor]
      norm_num
      ring

end Kirchhoff.Gevrey.MeanTransfer.Future

#print axioms Kirchhoff.Gevrey.MeanTransfer.Future.split_heavy_light
#print axioms Kirchhoff.Gevrey.MeanTransfer.Future.count_H
