module

public import Kirchhoff.Gevrey.Scale
public import Kirchhoff.Gevrey.FixedArcsClock
@[expose] public section

/-!
# Envelopes for the duration of every generation

Both bounds include integer rounding, the budget for extra returns,
the crossing from the preceding scale and the last connecting arc.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Scale

open Real Set Filter
open Duration (start)
open Cascade.Trial.ArcTable (fixedLower fixedUpper)
open scoped Topology

variable {L : Shift} {a R l u : ℝ} {J M : ℕ} {d : ℕ → ℝ}

def timeLo (J : ℕ) (R l : ℝ) := 4*l*(J:ℝ)^2/R
def timeHi (J M : ℕ) (a : ℝ) (R u : ℝ) := 8*u*(3+2*(M:ℝ)+2*a)*(J:ℝ)^2/R

/-- The auxiliary constants are independent of the generation and of
the finite truncation. The term for the following wait is included. -/
theorem time_envelopes (ha : 1 < a) (hL : L.Square a) (hg : 1 < a * L.d)
    (hJ : 1 ≤ J) (hR : 0 < R) (hl : 0 < l) (hu : 0 < u) (M j : ℕ) :
    timeLo J R l * FarSum.profile L j ≤ fixedLower (H a L J) a R l j ∧
    fixedUpper (H a L J) M a R u j ≤ timeHi J M a R u * FarSum.profile L j := by
  have ha' := zero_lt_one.trans ha
  constructor
  · unfold fixedLower timeLo
    apply le_trans _ (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (H_lower a L J j) (by positivity : 0 ≤ 4*l))
      (by positivity : 0 ≤ R*a^j))
    exact le_of_eq (by field_simp)
  · have hstep : 1 + 2*(M:ℝ) + 2*H a L J j + H a L J (j+1) ≤
        (3 + 2*(M:ℝ) + 2*a) * (2 * (J:ℝ)^2 * a^j * FarSum.profile L j) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left ((clock ha hL hg hJ).upper j)
        (by positivity : 0 ≤ 3 + 2*(M:ℝ) + 2*a))
      have hone := H_one_le ha hL hg hJ j
      have hm := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) M) hone
      linarith only [hone, hm, H_next ha hL hg hJ j]
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hstep
      (by positivity : 0 ≤ 4*u)) (by positivity : 0 ≤ R*a^j)).trans_eq
    unfold timeHi
    field_simp
    ring

#print axioms time_envelopes

end Kirchhoff.Gevrey.Scale
