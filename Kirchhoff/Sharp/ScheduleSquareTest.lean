module

public import Kirchhoff.Sharp.ScheduleSquareCut
public import Kirchhoff.Sharp.FarGeometric

@[expose] public section

/-!
# A scalar sufficient condition for the quadratic test

For a normalized duration D / (y A(y)), the condition is
y A(y) = o(A(exp(c y))) for each c > 0. The choice of a single
large translate makes this comparison uniform in every label.
-/

noncomputable section
namespace Kirchhoff.Sharp.Schedule

open Real Gevrey Filter Set

/-- Comparison of the factor at a linear scale and an exponential scale. -/
def ExponentialTest (A : ℝ → ℝ) : Prop :=
  ∀ c > 0, ∀ ε > 0, ∀ᶠ y : ℝ in atTop, y * A y ≤ ε * A (exp (c * y))

private theorem square_major {Z X D η x y u v : ℝ} (hX : 0 ≤ X) (hD : 0 < D)
    (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v)
    (h : Z * (x * u) ≤ η * v) :
    Z * X * (D * (1 / (y * v))) ≤ η * (X * (D * (1 / (x * u)))) / y := by
  calc
    _ = X * D / y * (Z / v) := by field_simp
    _ ≤ X * D / y * (η / (x * u)) :=
      mul_le_mul_of_nonneg_left ((div_le_div_iff₀ hv (mul_pos hx hu)).mpr h) (by positivity)
    _ = _ := by field_simp

variable {a L D : ℝ} {S : Shift} {A : ℝ → ℝ}

theorem square_of_factor (ha : 1 < a) (hg : 1 < a * S.d)
    (hL : 1 ≤ L) (hD : 0 < D)
    (hw : ∀ j, S.w j = D * (1 / ((L+j) * A (L+j))))
    (hp : ∀ x, L ≤ x → 0 < A x) (hm : MonotoneOn A (Ici L))
    (htest : ExponentialTest A) : S.Square a := by
  refine ⟨hg, ?_⟩
  intro Z hZ δ hδ
  let c := log (a * S.d)
  let η := δ / 4
  let ε := η / (Z+1)
  have ha₀ := zero_lt_one.trans ha
  have hL₀ := zero_lt_one.trans_le hL
  have hc : 0 < c := Real.log_pos hg
  have hη : 0 < η := by unfold η; positivity
  have hε : 0 < ε := by unfold ε; positivity
  have hZε : Z * ε ≤ η := by
    apply (mul_le_mul_of_nonneg_right (show Z ≤ Z+1 by linarith) hε.le).trans_eq
    exact mul_div_cancel₀ _ (by positivity : Z+1 ≠ 0)
  have he₀ : Tendsto (fun y : ℝ => exp (c * y)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc)
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((htest c hc ε hε).and
    (he₀.eventually (eventually_ge_atTop L)))
  let B := max L T
  have hB : L ≤ B := le_max_left _ _
  have ht : Tendsto (fun J : ℝ => η * J^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop hη
  filter_upwards [ht.eventually (eventually_ge_atTop (exp (c * B)))] with J hJ l s
  let X := J^2 * a^l
  let P := η * (X * S.w l)
  have hX : 0 ≤ X := by unfold X; positivity
  have hBl : L ≤ B + l := hB.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hLl : L ≤ L + l := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hscale : exp (c * (B+l)) ≤ P := by
    rw [mul_add, Real.exp_add, mul_comm c (l:ℝ), Real.exp_natCast_mul]
    have he : exp c = a * S.d := Real.exp_log (zero_lt_one.trans hg)
    rw [he]
    calc
      _ ≤ η * J^2 * (a^l * S.w l) :=
        mul_le_mul hJ (Shift.geometric_floor ha hg l)
          (pow_nonneg (zero_lt_one.trans hg).le l) (by positivity)
      _ = _ := by unfold P X; ring
  have hP : 1 ≤ P := (Real.one_le_exp_iff.mpr
    (mul_pos hc (hL₀.trans_le hBl)).le).trans hscale
  have htail (j : ℕ) (hj : ⌈P⌉₊ ≤ j) :
      Z * J^2 * a^l * S.w j ≤ P / (L+j) := by
    have hLj : L ≤ L+j := le_add_of_nonneg_right (Nat.cast_nonneg _)
    have he : exp (c * (B+l)) ≤ L+j :=
      hscale.trans ((Nat.le_ceil _).trans
        ((Nat.cast_le.mpr hj).trans (le_add_of_nonneg_left hL₀.le)))
    have hmajor : (L+l) * A (L+l) ≤ ε * A (L+j) := by
      have hle : L + l ≤ B + l := add_le_add hB le_rfl
      obtain ⟨hdom, hmid⟩ := hT (B+l) ((le_max_right _ _).trans
        (le_add_of_nonneg_right (Nat.cast_nonneg _)))
      apply (mul_le_mul hle (hm hLl hBl hle) (hp _ hLl).le (hL₀.trans_le hBl).le).trans
      exact hdom.trans (mul_le_mul_of_nonneg_left (hm hmid hLj he) hε.le)
    rw [mul_assoc Z (J^2) (a^l), hw j]
    unfold P
    rw [hw l]
    apply square_major hX hD (hL₀.trans_le hLl) (hL₀.trans_le hLj) (hp _ hLl) (hp _ hLj)
    apply (mul_le_mul_of_nonneg_left hmajor hZ).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hZε (hp _ hLj).le
  apply (square_cut hL hP (fun j => Z * J^2 * a^l * S.w j)
    (fun j => by have := S.positive j; positivity) htail s).trans_eq
  unfold P X η
  ring

end Kirchhoff.Sharp.Schedule

