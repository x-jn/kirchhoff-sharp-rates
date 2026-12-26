module

public import Kirchhoff.Sharp.ScheduleSquareCut
public import Kirchhoff.Sharp.FarGeometric
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# A static criterion for the quadratic transport test

The linear test uses a sum over the entire remaining tail. For periodic
averaging the same type of cutoff works with the smaller requirement
that (j+1) times the duration is uniformly small beyond the cutoff.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Shift

open Finset Filter Real

variable {L : Shift} {a : ℝ}

/-- A uniform bound on individual tail terms after a cutoff proportional
to the unscaled count of the tested generation. -/
def WeakTail (L : Shift) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 < B ∧ ∀ l j : ℕ,
    B * (a^l * L.w l) ≤ (j : ℝ) → ((j : ℝ)+1) * L.w j ≤ ε * L.w l

private theorem heavy_prefix {X Y : ℝ} {j : ℕ} (hX : 0 ≤ X) (hw : 1 ≤ X * L.w j)
    (hs : ∀ s : Finset ℕ, (∑ i ∈ s, min 1 ((X * L.w i)^2)) ≤ Y) :
    (j : ℝ)+1 ≤ Y := by
  calc
    _ = ∑ _i ∈ range (j+1), (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ range (j+1), min 1 ((X * L.w i)^2) := by
      apply sum_le_sum
      intro i hi
      have hij : i ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hi)
      exact le_min le_rfl (one_le_pow₀ (hw.trans
        (mul_le_mul_of_nonneg_left (L.decreasing hij) hX)))
    _ ≤ Y := hs _

theorem Square.weakTail (h : L.Square a) (ha : 1 < a) : L.WeakTail a := by
  intro ε hε
  obtain ⟨J₀,hJ₀⟩ := eventually_atTop.mp (h.cap 1 zero_le_one hε)
  let Q := max J₀ 1
  have hQ : 0 < Q := zero_lt_one.trans_le (le_max_right ..)
  have ha₀ := zero_lt_one.trans ha
  refine ⟨ε * Q^2, by positivity, ?_⟩
  intro l j hj
  have hc (J : ℝ) (hJ : Q ≤ J) (hw : 1 ≤ J^2 * a^l * L.w j) :
      (j : ℝ)+1 ≤ ε * (J^2 * a^l * L.w l) := by
    apply heavy_prefix (by positivity) hw
    simpa only [one_mul] using hJ₀ J ((le_max_left ..).trans hJ) l
  have hlow : Q^2 * a^l * L.w j < 1 := by
    by_contra! hh
    linarith only [hj, hc Q le_rfl hh]
  let J := √((a^l * L.w j)⁻¹)
  have hw := L.positive j
  have hJ : 0 ≤ J := Real.sqrt_nonneg _
  have he : J^2 * a^l * L.w j = 1 := by
    rw [mul_assoc]
    unfold J
    rw [Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]
  have hQJ : Q ≤ J := by
    by_contra! hq
    have h₀ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hJ hq.le 2)
        (by positivity : 0 ≤ a^l)) hw.le
    exact hlow.not_ge (he.ge.trans h₀)
  apply (mul_le_mul_of_nonneg_right (hc J hQJ he.ge) hw.le).trans_eq
  calc
    _ = ε * L.w l * (J^2 * a^l * L.w j) := by ring
    _ = _ := by rw [he, mul_one]

theorem WeakTail.square (h : L.WeakTail a) (ha : 1 < a) (hg : 1 < a * L.d) :
    L.Square a := by
  refine ⟨hg, ?_⟩
  intro Z hZ δ hδ
  let η := δ/4
  let ε := η/(Z+1)
  have ha₀ := zero_lt_one.trans ha
  have hη : 0 < η := by unfold η; positivity
  have hε : 0 < ε := by unfold ε; positivity
  have hZε : Z * ε ≤ η := by
    apply (mul_le_mul_of_nonneg_right (show Z ≤ Z+1 by linarith) hε.le).trans_eq
    exact mul_div_cancel₀ _ (by positivity : Z+1 ≠ 0)
  obtain ⟨B, _, hB⟩ := h ε hε
  have ht : Tendsto (fun J : ℝ => η*J^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop hη
  filter_upwards [ht.eventually (eventually_ge_atTop (max B 1))] with J hJ l s
  let Y := η * J^2 * (a^l * L.w l)
  have hw := L.positive l
  have hY : 1 ≤ Y := one_le_mul_of_one_le_of_one_le
    ((le_max_right ..).trans hJ) ((one_le_pow₀ hg.le).trans (geometric_floor ha hg l))
  have htail (j : ℕ) (hj : ⌈Y⌉₊ ≤ j) :
      Z * J^2 * a^l * L.w j ≤ Y / (1+j) := by
    have hcut : B * (a^l * L.w l) ≤ (j : ℝ) := by
      apply le_trans _ ((Nat.le_ceil Y).trans (Nat.cast_le.mpr hj))
      exact mul_le_mul_of_nonneg_right ((le_max_left ..).trans hJ) (by positivity)
    apply (le_div_iff₀ (by positivity : 0 < 1+(j : ℝ))).mpr
    calc
      _ = Z * J^2 * a^l * (((j : ℝ)+1) * L.w j) := by ring
      _ ≤ Z * J^2 * a^l * (ε * L.w l) :=
        mul_le_mul_of_nonneg_left (hB l j hcut) (by positivity)
      _ = Z * ε * (J^2 * (a^l * L.w l)) := by ring
      _ ≤ η * (J^2 * (a^l * L.w l)) := mul_le_mul_of_nonneg_right hZε (by positivity)
      _ = Y := by unfold Y; ring
  apply (Sharp.Schedule.square_cut le_rfl hY (fun j => Z * J^2 * a^l * L.w j)
    (fun j => by have := L.positive j; positivity) htail s).trans_eq
  unfold Y η
  ring

theorem square_iff_weakTail (ha : 1 < a) :
    L.Square a ↔ 1 < a * L.d ∧ L.WeakTail a :=
  ⟨fun h => ⟨h.growth, h.weakTail ha⟩, fun h => h.2.square ha h.1⟩

#print axioms square_iff_weakTail

end Kirchhoff.Gevrey.Shift
