module

public import Kirchhoff.Sharp.Bands

@[expose] public section

/-!
# Reading the clock at physical frequencies

The dilation can be any fixed positive real number. A change in dilation
affects the constants but leaves both the partition and the solution intact.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Gevrey Set Filter
open scoped Topology

variable {a R T : ℝ} {L : Shift} {φ : ℝ → ℝ} {v w d : ℕ → ℝ}
  {i : ℝ → ℕ} {u : ℝ → ℝ → ℝ}

def grid (a R : ℝ) (φ : ℝ → ℝ) (j : ℕ) := φ (R * a^j) / (R * a^j)

theorem Window.grid (hW : Window a L φ) (ha : 1 < a) (hR : 0 < R) :
    ∃ c > 0, ∃ C > 0, ∀ j, c * L.w j ≤ Sharp.grid a R φ j ∧
      Sharp.grid a R φ j ≤ C * L.w j := by
  obtain ⟨c,hc,C,hC,h⟩ := hW R hR R hR
  have ha' := zero_lt_one.trans ha
  refine ⟨c/R,by positivity,C/R,by positivity,fun j => ?_⟩
  have hp : 0 < R * a^j := by positivity
  obtain ⟨hl,hu⟩ := h j (R*a^j) le_rfl le_rfl
  rw [Sharp.grid,le_div_iff₀ hp,div_le_iff₀ hp]
  exact ⟨(le_of_eq (by field_simp)).trans hl, hu.trans_eq (by field_simp)⟩

theorem Bands.change_duration (h : Bands a w T u d i) (hw : Summable w)
    (hpos : ∀ j, 0 < w j) {m M : ℝ} (hm : 0 < m) (hM : 0 < M)
    (hv : ∀ j, m * w j ≤ v j ∧ v j ≤ M * w j) :
    Summable v ∧ Bands a v T u d i := by
  have hs : Summable v := Summable.of_nonneg_of_le
    (fun j => ((mul_pos hm (hpos j)).trans_le (hv j).1).le)
    (fun j => (hv j).2) (hw.mul_left M)
  refine ⟨hs,h.positive,h.total,?_,h.covers,h.limit,?_,h.moments⟩
  · obtain ⟨c,hc,C,hC,hd⟩ := h.lengths
    refine ⟨c/M,by positivity,C/m,by positivity,fun j => ?_⟩
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div,div_le_iff₀ hM,le_div_iff₀ hm]
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_left (hv j).2 hc.le,
        mul_le_mul_of_nonneg_right (hd j).1 hM.le]
    · nlinarith only [mul_le_mul_of_nonneg_left (hv j).1 hC.le,
        mul_le_mul_of_nonneg_right (hd j).2 hm.le]
  · obtain ⟨c,hc,C,hC,hd⟩ := h.clock
    refine ⟨c/M,by positivity,C/m,by positivity,fun j t ht => ?_⟩
    have hl : m * tail w j ≤ tail v j := by
      rw [tail, tail, ← tsum_mul_left]
      exact ((sum_from hw j).mul_left m).tsum_le_tsum (fun k => (hv _).1) (sum_from hs j)
    have hu : tail v j ≤ M * tail w j := by
      rw [tail, tail, ← tsum_mul_left]
      exact (sum_from hs j).tsum_le_tsum (fun k => (hv _).2) ((sum_from hw j).mul_left M)
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div,div_le_iff₀ hM,le_div_iff₀ hm]
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_left hu hc.le,
        mul_le_mul_of_nonneg_right (hd j t ht).1 hM.le]
    · nlinarith only [mul_le_mul_of_nonneg_left hl hC.le,
        mul_le_mul_of_nonneg_right (hd j t ht).2 hm.le]

theorem Bands.sample (h : Bands a L.w T u d i) (hW : Window a L φ)
    (ha : 1 < a) (hR : 0 < R) :
    Summable (grid a R φ) ∧ Bands a (grid a R φ) T u d i := by
  obtain ⟨_,hm,_,hM,hv⟩ := hW.grid ha hR
  exact h.change_duration L.sums L.positive hm hM hv

#print axioms Bands.sample

end Kirchhoff.Sharp
