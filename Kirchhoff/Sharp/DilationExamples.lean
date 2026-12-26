module

public import Kirchhoff.Sharp.Dilation
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

/-!
# Weights for the dilation criterion

A limit for a single dilation ratio is sufficient. An independent family
allows a completely arbitrary sequence of successive ratios in a fixed
closed subinterval of the admissible range.
-/

noncomputable section
namespace Kirchhoff.Sharp.Dilation

open Real Filter Set Finset
open scoped Topology

variable {φ : ℝ → ℝ} {b p D X q : ℝ} {r : ℕ → ℝ}

theorem of_ratio_limit (hq : 1 < q) (hq' : q < b)
    (hX : 0 < X) (hφ : 0 < φ X) (hm : MonotoneOn φ (Ici X))
    (ht : Tendsto (fun x => φ (b*x) / φ x) atTop (𝓝 q)) :
    ∃ p D Y : ℝ, 1 < p ∧ D < b ∧ 0 < Y ∧ 0 < φ Y ∧ MonotoneOn φ (Ici Y) ∧
      ∀ x ≥ Y, p * φ x ≤ φ (b*x) ∧ φ (b*x) ≤ D * φ x := by
  obtain ⟨p,hp,hp'⟩ := exists_between hq
  obtain ⟨D,hD,hD'⟩ := exists_between hq'
  obtain ⟨Y,hY⟩ := eventually_atTop.mp ((eventually_ge_atTop X).and
    ((ht.eventually (eventually_gt_nhds hp')).and (ht.eventually_lt_const hD)))
  have hy := (hY Y le_rfl).1
  refine ⟨p,D,Y,hp,hD',hX.trans_le hy,hφ.trans_le (hm le_rfl hy hy),
    hm.mono (Ici_subset_Ici.mpr hy),?_⟩
  intro x hx
  obtain ⟨h₀,h₁,h₂⟩ := hY x hx
  have hpos := hφ.trans_le (hm le_rfl h₀ h₀)
  exact ⟨(le_div_iff₀ hpos).mp h₁.le,(div_le_iff₀ hpos).mp h₂.le⟩

/-- On the jth geometric shell the value is the product of the first
j prescribed ratios. -/
def stairs (b : ℝ) (r : ℕ → ℝ) (x : ℝ) :=
  ∏ j ∈ range ⌊log x / log b⌋₊, r j

theorem stairs_one (b : ℝ) (r : ℕ → ℝ) : stairs b r 1 = 1 := by simp [stairs]

theorem stairs_step (hb : 1 < b) (r : ℕ → ℝ) {x : ℝ} (hx : 1 ≤ x) :
    stairs b r (b*x) = stairs b r x * r ⌊log x / log b⌋₊ := by
  have hl := log_pos hb
  have hm := log_nonneg hx
  unfold stairs
  rw [log_mul (zero_lt_one.trans hb).ne' (zero_lt_one.trans_le hx).ne',add_div,
    div_self hl.ne',add_comm,Nat.floor_add_one (div_nonneg hm hl.le),prod_range_succ]

theorem stairs_criterion (hb : 1 < b) (hp : 1 < p)
    (hr : ∀ j, p ≤ r j ∧ r j ≤ D) :
    MonotoneOn (stairs b r) (Ici 1) ∧
      ∀ x ≥ 1, p * stairs b r x ≤ stairs b r (b*x) ∧
        stairs b r (b*x) ≤ D * stairs b r x := by
  have hpos (n : ℕ) : 0 < ∏ j ∈ range n, r j :=
    prod_pos fun j _ => (zero_lt_one.trans hp).trans_le (hr j).1
  constructor
  · have hm : Monotone (fun n => ∏ j ∈ range n, r j) := by
      apply monotone_nat_of_le_succ
      intro n
      rw [prod_range_succ]
      exact le_mul_of_one_le_right (hpos n).le (hp.le.trans (hr n).1)
    intro x hx y _ hxy
    exact hm (Nat.floor_mono (div_le_div_of_nonneg_right
      (log_le_log (zero_lt_one.trans_le hx) hxy) (log_pos hb).le))
  · intro x hx
    rw [stairs_step hb r hx,mul_comm (stairs b r x)]
    exact ⟨mul_le_mul_of_nonneg_right (hr _).1 (hpos _).le,
      mul_le_mul_of_nonneg_right (hr _).2 (hpos _).le⟩

/-- A limit of dilation ratios would force convergence of the input
sequence itself. -/
theorem stairs_limit (hb : 1 < b) (hr : ∀ j, 0 < r j)
    (ht : Tendsto (fun x => stairs b r (b*x) / stairs b r x) atTop (𝓝 q)) :
    Tendsto r atTop (𝓝 q) := by
  apply (ht.comp (tendsto_pow_atTop_atTop_of_one_lt hb)).congr'
  filter_upwards with j
  have hj : 0 < stairs b r (b^j) := prod_pos fun _ _ => hr _
  change stairs b r (b*b^j) / stairs b r (b^j) = r j
  rw [stairs_step hb r (one_le_pow₀ hb.le), log_pow, mul_div_cancel_right₀ _ (log_pos hb).ne',
    Nat.floor_natCast,mul_div_cancel_left₀ _ hj.ne']

#print axioms of_ratio_limit
#print axioms stairs_criterion
#print axioms stairs_limit

end Kirchhoff.Sharp.Dilation
