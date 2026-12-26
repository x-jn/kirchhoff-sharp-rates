module

public import Kirchhoff.Sharp.PeriodicNaturalSum
public import Kirchhoff.Sharp.PeriodicNaturalEnvelope
public import Kirchhoff.Sharp.Dilation
public import Kirchhoff.Sharp.AsymptoticTail

@[expose] public section

/-!
# An intrinsic description of the periodic transport class

For a positive nondecreasing weight, one usable grid is equivalent to
every grid. The three conditions below refer only to the weight at
physical frequencies. Convergence of the nonquasianalytic integral
follows from them.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Gevrey MeasureTheory

/-- Uniform lower growth at one dilation, a uniform upper bound on the
ratio of later to earlier durations, and a comparison on the log scale. -/
structure NaturalWeight (φ : ℝ → ℝ) : Prop where
  growth : ∃ b > (1 : ℝ), ∀ x ≥ (1 : ℝ), 2 * φ x ≤ φ (b*x)
  durations : ∃ C > (0 : ℝ), ∀ x ≥ (1 : ℝ), ∀ y ≥ x,
    φ y / y ≤ C * (φ x / x)
  tail : LogTail φ

variable {φ : ℝ → ℝ} {a : ℝ} {L : Shift}

theorem NaturalWeight.summable (h : NaturalWeight φ)
    (hp : ∀ x > 0, 0 < φ x) (ha : 1 < a) :
    Summable (fun j : ℕ => φ (a^j) / a^j) := by
  obtain ⟨C,hC,hu⟩ := h.durations
  apply h.tail.summable ha (fun _ hx => hp _ (zero_lt_one.trans_le hx))
    (mul_pos hC (hp _ one_pos))
  intro x hx
  simpa only [div_one] using (div_le_iff₀ (zero_lt_one.trans_le hx)).mp (hu 1 le_rfl x hx)

theorem NaturalWeight.integrable (h : NaturalWeight φ)
    (hp : ∀ x > 0, 0 < φ x) (hm : MonotoneOn φ (Ioi 0)) :
    IntegrableOn (fun x => φ x / x^2) (Ioi 1) := by
  have hm' : MonotoneOn φ (Ici 1) :=
    hm.mono (fun _ hx => zero_lt_one.trans_le hx)
  apply (integrableOn_iff_summable_grid (by norm_num : (1:ℝ)<2)
    (hp _ one_pos) hm' one_pos le_rfl).mpr
  simpa only [mul_one] using h.summable hp (by norm_num : (1:ℝ)<2)

/-- An explicit construction by monotone majorization and geometric
smoothing. The choice of normalized profile can depend on the dilation. -/
theorem NaturalWeight.schedule (h : NaturalWeight φ)
    (hp : ∀ x > 0, 0 < φ x) (hm : MonotoneOn φ (Ioi 0)) (ha : 1 < a) :
    ∃ L : Shift, L.Square a ∧ Window a L φ := by
  obtain ⟨b,hb,hl⟩ := h.growth
  obtain ⟨C,hC,hu⟩ := h.durations
  obtain ⟨S,hS,A,hA,M,hM,hs⟩ :=
    Grid.profile ha hb hC hp hm hl hu (h.summable hp ha)
  have htwo : (1:ℝ) < 2 := by norm_num
  have hupper (x : ℝ) (hx : 1 ≤ x) : φ (2*x) ≤ (2*C) * φ x := by
    have hx₀ := zero_lt_one.trans_le hx
    have hy := le_mul_of_one_le_left hx₀.le htwo.le
    have hb' := hu _ hx _ hy
    exact ((div_le_iff₀ (hx₀.trans_le hy)).mp hb').trans_eq (by field_simp)
  have hw : Window a S φ := by
    apply Dilation.window ha htwo (mul_pos two_pos hC) one_pos hp hm hupper hA hM
    simpa only [one_mul] using hs
  exact ⟨S, (hw.square_iff_logTail ha hS).mpr h.tail, hw⟩

private theorem shifted_growth (ha : 1 < a) (hg : 1 < a * L.d) (l k : ℕ) :
    a^l * L.w l * (a*L.d)^k ≤ a^(l+k) * L.w (l+k) := by
  have ha₀ := zero_lt_one.trans ha
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (a*L.d), ← mul_assoc]
    apply (mul_le_mul_of_nonneg_right ih (zero_lt_one.trans hg).le).trans
    rw [← Nat.add_assoc, pow_succ]
    apply le_trans _ (mul_le_mul_of_nonneg_left (L.step (l+k)) (by positivity : 0 ≤ a^(l+k)*a))
    exact le_of_eq (by ring)

/-- No monotonicity or continuity is required to read the three scalar
conditions from a successful window and a single normalized profile. -/
theorem Window.natural (h : Window a L φ) (ha : 1 < a) (hs : L.Square a) :
    NaturalWeight φ := by
  have ha₀ := zero_lt_one.trans ha
  obtain ⟨c,C,hb⟩ := Grid.bounds ha h
  have hc := hb.small
  have hC := hb.large
  refine ⟨?_, ⟨C/c,by positivity,?_⟩, (h.square_iff_logTail ha hs.growth).mp hs⟩
  · obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (2*C/c) hs.growth
    let n := k+1
    have hn : 2*C ≤ (a*L.d)^n * c := (div_le_iff₀ hc).mp
      (hk.le.trans (pow_le_pow_right₀ hs.growth.le (Nat.le_succ _)))
    refine ⟨a^n,one_lt_pow₀ ha (Nat.succ_ne_zero k),?_⟩
    intro x hx
    obtain ⟨l,hl,hu⟩ := exists_nat_pow_near hx ha
    have hw := L.positive l
    have hl' : a^(l+n) ≤ a^n*x := by
      rw [Nat.add_comm, pow_add]
      exact mul_le_mul_of_nonneg_left hl (by positivity)
    have hu' : a^n*x ≤ a^(l+n+1) := by
      rw [show l+n+1 = n+(l+1) by omega, pow_add a n]
      exact mul_le_mul_of_nonneg_left hu.le (by positivity)
    apply (mul_le_mul_of_nonneg_left (hb.count l x hl hu.le).2 zero_le_two).trans
    apply le_trans _ (hb.count (l+n) _ hl' hu').1
    calc
      _ = 2*C * (a^l * L.w l) := by ring
      _ ≤ (a*L.d)^n * c * (a^l * L.w l) := mul_le_mul_of_nonneg_right hn (by positivity)
      _ = c * (a^l * L.w l * (a*L.d)^n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (shifted_growth ha hs.growth l n) hc.le
  · intro x hx y hy
    obtain ⟨l,hl,hu⟩ := exists_nat_pow_near hx ha
    obtain ⟨j,hj,hv⟩ := exists_nat_pow_near (hx.trans hy) ha
    have hlj : l ≤ j := by
      by_contra! hlt
      exact (hl.trans_lt (hy.trans_lt hv)).not_ge
        (pow_le_pow_right₀ ha.le (show j+1 ≤ l from hlt))
    calc
      _ ≤ C * L.w j := (hb.duration j y hj hv.le).2
      _ ≤ C * L.w l := mul_le_mul_of_nonneg_left (L.decreasing hlj) hC.le
      _ = C/c * (c * L.w l) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hb.duration l x hl hu.le).1 (by positivity)

/-- The physical test, a schedule on one geometric grid, and a schedule
on every geometric grid give the same class of positive monotone weights. -/
theorem naturalWeight_iff (hp : ∀ x > 0, 0 < φ x) (hm : MonotoneOn φ (Ioi 0)) :
    (NaturalWeight φ ↔ ∃ a : ℝ, 1 < a ∧ ∃ L : Shift, L.Square a ∧ Window a L φ) ∧
    (NaturalWeight φ ↔ ∀ a : ℝ, 1 < a → ∃ L : Shift, L.Square a ∧ Window a L φ) := by
  have hm' : (∃ a : ℝ, 1 < a ∧ ∃ L : Shift, L.Square a ∧ Window a L φ) →
      NaturalWeight φ := by
    rintro ⟨a,ha,L,hL,hW⟩
    exact hW.natural ha hL
  exact ⟨⟨fun h => ⟨2,one_lt_two,h.schedule hp hm one_lt_two⟩,hm'⟩,
    ⟨fun h _ ha => h.schedule hp hm ha, fun h => hm' ⟨2,one_lt_two,h 2 one_lt_two⟩⟩⟩

#print axioms NaturalWeight.integrable
#print axioms naturalWeight_iff

end Kirchhoff.Sharp
