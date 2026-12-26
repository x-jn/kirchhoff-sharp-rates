module

public import Kirchhoff.Sharp.PeriodicNatural

@[expose] public section

/-!
# Removing monotonicity from the test on the physical half-line

Between x and y the lower growth inequality can be iterated until the
first dilation beyond y. The bound on later durations then compares
the overshoot with the weight at y. This gives a monotone envelope
within a constant factor, even for a discontinuous weight.
-/

noncomputable section
namespace Kirchhoff.Sharp.NaturalWeight

open Real Set Gevrey

variable {φ : ℝ → ℝ} {b C : ℝ}

private theorem growth_iter (hb : 1 < b)
    (hl : ∀ x ≥ (1 : ℝ), 2 * φ x ≤ φ (b*x)) {x : ℝ}
    (hx : 1 ≤ x) (hp : 0 < φ x) (n : ℕ) : φ x ≤ φ (b^n*x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    have hg := hl (b^n*x) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb.le) hx)
    exact ih.trans ((le_mul_of_one_le_left (hp.le.trans ih) one_le_two).trans hg)

/-- A single positive value at the bottom forces positivity at every
higher frequency. -/
theorem positive (h : NaturalWeight φ) (hp : 0 < φ 1) {y : ℝ} (hy : 1 ≤ y) :
    0 < φ y := by
  obtain ⟨b,hb,hl⟩ := h.growth
  obtain ⟨C,hC,hu⟩ := h.durations
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt y hb
  have hv : φ 1 ≤ φ (b^k) := by simpa using growth_iter hb hl le_rfl hp k
  have hy₀ := zero_lt_one.trans_le hy
  have h₁ := (div_pos (hp.trans_le hv) (hy₀.trans hk)).trans_le (hu _ hy _ hk.le)
  simpa only [zero_mul] using (lt_div_iff₀ hy₀).mp (pos_of_mul_pos_right h₁ hC.le)

theorem bounded_by_later (h : NaturalWeight φ) (hp : 0 < φ 1) :
    ∃ D > (0 : ℝ), ∀ x ≥ (1 : ℝ), ∀ y ≥ x, φ x ≤ D * φ y := by
  obtain ⟨b,hb,hl⟩ := h.growth
  obtain ⟨C,hC,hu⟩ := h.durations
  have hb₀ := zero_lt_one.trans hb
  refine ⟨C*b, by positivity, ?_⟩
  intro x hx y hy
  have hx₀ := zero_lt_one.trans_le hx
  have hy₀ := hx₀.trans_le hy
  obtain ⟨n,hn,hk⟩ := exists_nat_pow_near ((one_le_div hx₀).mpr hy) hb
  have hlower := (div_lt_iff₀ hx₀).mp hk
  have hupper : b^(n+1)*x ≤ b*y := by
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hx₀).mp hn) hb₀.le
  have hp' := h.positive hp (hx.trans hy)
  apply (growth_iter hb hl hx (h.positive hp hx) (n+1)).trans
  apply ((div_le_iff₀ (hy₀.trans hlower)).mp (hu _ (hx.trans hy) _ hlower.le)).trans
  exact (mul_le_mul_of_nonneg_left hupper
    (by positivity : 0 ≤ C * (φ y / y))).trans_eq (by field_simp)

/-- The monotone comparison weight is defined below frequency one by
a constant extension. Above one both constants are uniform. -/
theorem majorant (h : NaturalWeight φ) (hp : 0 < φ 1) :
    ∃ ψ : ℝ → ℝ, Monotone ψ ∧ (∀ x, 0 < ψ x) ∧
      (∃ D > (0 : ℝ), ∀ x, φ (max 1 x) ≤ ψ x ∧ ψ x ≤ D * φ (max 1 x)) ∧
      NaturalWeight ψ := by
  obtain ⟨b,hb,hl⟩ := h.growth
  obtain ⟨C,hC,hu⟩ := h.durations
  obtain ⟨D,hD,hcmp⟩ := h.bounded_by_later hp
  let S := fun x : ℝ => φ '' Icc 1 (max 1 x)
  let ψ := fun x : ℝ => sSup (S x)
  have bound (x : ℝ) (T : ℝ) (hx : ∀ z ∈ Icc 1 (max 1 x), φ z ≤ T) : ψ x ≤ T := by
    apply csSup_le ((nonempty_Icc.mpr (le_max_left 1 x)).image φ)
    rintro _ ⟨z,hz,rfl⟩
    exact hx z hz
  have below (x z : ℝ) (hz : 1 ≤ z) (hz' : z ≤ max 1 x) : φ z ≤ ψ x := by
    apply le_csSup _ (mem_image_of_mem φ (show z ∈ Icc 1 (max 1 x) from ⟨hz,hz'⟩))
    refine ⟨D * φ (max 1 x), ?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact hcmp _ hv.1 _ hv.2
  have hbr (x : ℝ) : φ (max 1 x) ≤ ψ x ∧ ψ x ≤ D * φ (max 1 x) :=
    ⟨below _ _ (le_max_left _ _) le_rfl, bound _ _ fun _ hz => hcmp _ hz.1 _ hz.2⟩
  have hr (x : ℝ) (hx : 1 ≤ x) : φ x ≤ ψ x ∧ ψ x ≤ D * φ x := by
    simpa only [max_eq_right hx] using hbr x
  have hr' (x : ℝ) (hx : 1 ≤ x) : φ x / x ≤ ψ x / x ∧ ψ x / x ≤ D * (φ x / x) := by
    have hx₀ := zero_le_one.trans hx
    exact ⟨div_le_div_of_nonneg_right (hr x hx).1 hx₀,
      (div_le_div_of_nonneg_right (hr x hx).2 hx₀).trans_eq (mul_div_assoc ..)⟩
  refine ⟨ψ, ?_, fun x => hp.trans_le (below _ _ le_rfl (le_max_left _ _)),
    ⟨D,hD,hbr⟩, ⟨b,hb,?_⟩, ⟨D*C,mul_pos hD hC,?_⟩, ?_⟩
  · intro x y hxy
    exact bound _ _ fun z hz => below _ z hz.1 (hz.2.trans (max_le_max le_rfl hxy))
  · intro x hx
    rw [mul_comm, ← le_div_iff₀ two_pos]
    apply bound
    intro z hz
    have hz' : z ≤ x := hz.2.trans_eq (max_eq_right hx)
    rw [le_div_iff₀ two_pos, mul_comm]
    apply (hl z hz.1).trans
    exact below _ _ (one_le_mul_of_one_le_of_one_le hb.le hz.1)
      ((mul_le_mul_of_nonneg_left hz' (zero_le_one.trans hb.le)).trans (le_max_right ..))
  · intro x hx y hy
    apply (hr' y (hx.trans hy)).2.trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hu _ hx _ hy).trans
      (mul_le_mul_of_nonneg_left (hr' x hx).1 hC.le)) hD.le
  · intro ε hε
    obtain ⟨B,hB,hcut⟩ := h.tail (ε / D) (div_pos hε hD)
    refine ⟨B,hB,?_⟩
    intro x hx y hy hxy
    have hcut' := hcut x hx y hy ((mul_le_mul_of_nonneg_left (hr x hx).1 hB.le).trans hxy)
    apply (mul_le_mul_of_nonneg_left (hr' y hy).2 (Real.log_nonneg hy)).trans
    rw [mul_left_comm]
    apply (mul_le_mul_of_nonneg_left hcut' hD.le).trans
    rw [← mul_assoc, mul_div_cancel₀ _ hD.ne']
    exact mul_le_mul_of_nonneg_left (hr' x hx).1 hε.le

#print axioms majorant

end Kirchhoff.Sharp.NaturalWeight
