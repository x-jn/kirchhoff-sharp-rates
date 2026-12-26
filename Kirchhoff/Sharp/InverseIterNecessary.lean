module

public import Kirchhoff.Sharp.InverseIterGrid
public import Kirchhoff.Sharp.InverseIterPeak
public import Kirchhoff.Sharp.InverseIterWeight

@[expose] public section

/-!
# Sharp necessary bounds at every finite logarithmic depth

The geometric base e identifies the spectral grid with the exact
scalar wait, after discarding a finite prefix. This proof is independent
of the construction of a singular solution.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {d : ℕ} {q r T : ℝ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

theorem iter_necessary (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hr : 0 < r) (hw : Data (iterWeight q d) r u₀ u₁) (hb : unbounded T u) :
    1 < q ∧
    (∃ c > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), tower (d+1) < I T u h ∧
      c * h ^ (-1 / (q-1)) ≤ log^[d+1] (I T u h)) ∧
    (∃ c > 0, ∃ᶠ h in 𝓝[>] (0:ℝ), h < T ∧ tower (d+1) < M u (T-h) ∧
      c * h ^ (-1 / (q-1)) ≤ log^[d+1] (M u (T-h))) := by
  have hE : 0 < doubledEnergy u 0 := (valid hu hT).E_pos hb
  obtain ⟨x₀, hx, hm⟩ := iterWeight_mono q d
  have hp := iterWeight_pos hx q d
  let a : ℝ := exp 1
  have ha : 1 < a := one_lt_exp_iff.mpr zero_lt_one
  have ha' := one_pos.trans ha
  have hκ₀ : 0 < (1-1/a)*r/(doubledEnergy u 0+1) := by
    have : 0 < 1-1/a := sub_pos.mpr ((div_lt_iff₀ ha').mpr (by simpa only [one_mul] using ha))
    positivity
  obtain ⟨κ, hκ, hκ'⟩ := exists_between hκ₀
  have hd := sub_pos.mpr ha
  obtain ⟨A, hA, hA'⟩ := exists_between
    (Real.sqrt_pos_of_pos (by positivity : 0 < r/(2*a)*(a-1)/κ))
  have he := (lt_div_iff₀' hκ).mp ((Real.lt_sqrt hA.le).mp hA')
  obtain ⟨hs, hpeak⟩ := geometric_peaks hu hT hr hw hb hp hm ha hκ hκ' hA he
  have hq := (iter_grid_summable (n := d) (q := q)).mp hs
  have hc := iter_grid_profile hq hκ d
  have ht := (gridTail_tendsto (iterWeight q d) a).const_mul κ
  rw [mul_zero] at ht
  exact ⟨hq, iter_grid_eventually ha hq (by positivity : 0 < r/(2*a) * iterWeight q d x₀)
      hT hc ht (integral_grid_barrier hu hT hr hw hb hp hm ha hκ'),
    iter_grid_peaks (Y := fun h => M u (T-h)) ha hq hA hc ht hpeak⟩

#print axioms iter_necessary

end Kirchhoff.Sharp
