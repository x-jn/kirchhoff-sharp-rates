module

public import Kirchhoff.Sharp.WeakTraceCut
public import Kirchhoff.Sharp.WeakTraceRates

@[expose] public section

/-!
# Terminal spectral conditions implying the critical moment

Only an eventual comparison at the integer frequencies is needed.
Every positive power times any real power of the shifted logarithm
satisfies this condition at every positive radius.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Filter

variable {r γ b : ℝ} {φ : ℝ → ℝ} {p q : ℕ → ℝ}

theorem TerminalData.critical (h : TerminalData φ r p q)
    (hw : ∀ᶠ n in atTop, log (freq n) ≤ 2*r*φ (freq n)) : Critical p q := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hw
  unfold Critical
  apply (summable_nat_add_iff N).mp
  unfold TerminalData at h
  refine Summable.of_nonneg_of_le (fun n =>
    mul_nonneg (freq_pos _).le (add_nonneg (sq_nonneg _) (sq_nonneg _))) ?_
    ((summable_nat_add_iff N).mpr h)
  intro n
  apply mul_le_mul_of_nonneg_right _ (add_nonneg (sq_nonneg _) (sq_nonneg _))
  exact (Real.log_le_iff_le_exp (freq_pos _)).mp (hN _ (Nat.le_add_left ..))

theorem TerminalData.critical_power_log (h : TerminalData (weight γ b) r p q)
    (hγ : 0 < γ) (hr : 0 < r) : Critical p q := by
  have hf : Tendsto freq atTop atTop := tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ))
    (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  apply h.critical
  filter_upwards [hf.eventually (weight_dominate hγ b (1/(2*r)))] with n hn
  rw [one_div,inv_mul_eq_div] at hn
  exact (div_le_iff₀' (by positivity : 0 < 2*r)).mp hn

end Kirchhoff.Sharp

#print axioms Kirchhoff.Sharp.TerminalData.critical_power_log
