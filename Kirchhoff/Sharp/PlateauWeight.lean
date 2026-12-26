module

public import Kirchhoff.Sharp.PlateauObstruction
public import Kirchhoff.Sharp.AsymptoticTail
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section

/-!
# A regular weight with no good schedule

The envelope of square roots joined to lines interpolates the prescribed
values at powers of two. It is Lipschitz and strictly increasing, with
the quotient by the argument nonincreasing.
-/

noncomputable section
namespace Kirchhoff.Sharp.Plateau

open Gevrey Real Set

def basis (j : ℕ) (x : ℝ) := min x (√x * √(2^j)) * profile.w j

def weight (x : ℝ) := ⨆ j, basis j x

variable {x y t : ℝ}

private theorem basis_le (hx : 0 ≤ x) (j : ℕ) : basis j x ≤ x := by
  have hw : profile.w j ≤ 1 := (profile.decreasing (Nat.zero_le j)).trans_eq profile.initial
  exact (mul_le_mul_of_nonneg_right (min_le_left ..) (profile.positive j).le).trans
    (mul_le_of_le_one_right hx hw)

private theorem le_weight (hx : 0 ≤ x) (j : ℕ) : basis j x ≤ weight x :=
  le_ciSup (f := fun i => basis i x)
    ⟨x, by rintro _ ⟨i,rfl⟩; exact basis_le hx i⟩ j

theorem weight_le (hx : 0 ≤ x) : weight x ≤ x := ciSup_le (basis_le hx)

theorem weight_pos (hx : 0 < x) : 0 < weight x := by
  apply lt_of_lt_of_le _ (le_weight hx.le 0)
  exact mul_pos (lt_min hx (by positivity)) (profile.positive _)

private theorem root_mono : Monotone (fun j : ℕ => √(2^j) * profile.w j) := by
  apply monotone_nat_of_le_succ
  intro j
  have h₂ : (4:ℝ)/3 ≤ √2 := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hw : profile.w j * (3/4) ≤ profile.w (j+1) := profile.step j
  have hw₀ := profile.positive j
  rw [pow_succ, sqrt_mul (by positivity), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (mul_le_mul h₂ hw (by positivity) (by positivity))
  exact le_of_eq (by ring)

theorem dyadic (n : ℕ) : weight (2^n) = 2^n * profile.w n := by
  apply le_antisymm
  · refine ciSup_le fun j => ?_
    rcases le_total n j with h | h
    · exact (mul_le_mul_of_nonneg_right (min_le_left ..) (profile.positive _).le).trans
        (mul_le_mul_of_nonneg_left (profile.decreasing h) (by positivity))
    · calc
        _ ≤ (√(2^n) * √(2^j)) * profile.w j :=
          mul_le_mul_of_nonneg_right (min_le_right ..) (profile.positive _).le
        _ = √(2^n) * (√(2^j) * profile.w j) := mul_assoc ..
        _ ≤ √(2^n) * (√(2^n) * profile.w n) :=
          mul_le_mul_of_nonneg_left (root_mono h) (by positivity)
        _ = _ := by rw [← mul_assoc, mul_self_sqrt (by positivity)]
  · simpa only [basis,mul_self_sqrt (by positivity : (0:ℝ) ≤ 2^n),min_self] using
      le_weight (by positivity : (0:ℝ) ≤ 2^n) n

theorem dilation (hx : 0 < x) (ht : 1 ≤ t) :
    √t * weight x ≤ weight (t*x) ∧ weight (t*x) ≤ t * weight x := by
  have ht₀ := zero_lt_one.trans_le ht
  have hst : √t ≤ t := sqrt_le_iff.mpr ⟨ht₀.le,by nlinarith⟩
  constructor
  · rw [mul_comm, ← le_div_iff₀ (sqrt_pos.mpr ht₀)]
    refine ciSup_le fun j => (le_div_iff₀ (sqrt_pos.mpr ht₀)).mpr ?_
    apply le_trans _ (le_weight (mul_pos ht₀ hx).le j)
    unfold basis
    rw [mul_comm _ (√t),← mul_assoc,mul_min_of_nonneg _ _ (sqrt_nonneg t),
      sqrt_mul ht₀.le, mul_assoc]
    exact mul_le_mul_of_nonneg_right (min_le_min (mul_le_mul_of_nonneg_right hst hx.le)
      le_rfl) (profile.positive _).le
  · refine ciSup_le fun j => ?_
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_weight hx.le j) ht₀.le)
    unfold basis
    rw [← mul_assoc t (min ..),mul_min_of_nonneg _ _ ht₀.le,sqrt_mul ht₀.le,mul_assoc]
    exact mul_le_mul_of_nonneg_right (min_le_min le_rfl
      (mul_le_mul_of_nonneg_right hst (by positivity))) (profile.positive _).le

theorem doubling (hx : 0 < x) :
    (3/2) * weight x ≤ weight (2*x) ∧ weight (2*x) ≤ 2 * weight x := by
  refine ⟨?_,(dilation hx one_le_two).2⟩
  rw [mul_comm,← le_div_iff₀ (by norm_num : (0:ℝ) < 3/2)]
  refine ciSup_le fun j => (le_div_iff₀ (by norm_num : (0:ℝ) < 3/2)).mpr ?_
  apply le_trans _ (le_weight (by positivity : (0:ℝ) ≤ 2*x) (j+1))
  have he : √(2*x) * √(2^(j+1)) = 2 * (√x * √(2^j)) := by
    rw [pow_succ',sqrt_mul zero_le_two,sqrt_mul zero_le_two,
      mul_mul_mul_comm,mul_self_sqrt zero_le_two]
  unfold basis
  rw [he,← mul_min_of_nonneg _ _ zero_le_two]
  have hw : profile.w j * (3/4) ≤ profile.w (j+1) := profile.step j
  apply le_trans _ (mul_le_mul_of_nonneg_left hw
    (show 0 ≤ 2 * min x (√x * √(2^j)) by positivity))
  exact le_of_eq (by ring)

theorem weight_strict : StrictMonoOn weight (Ioi 0) := by
  intro x hx y _ h
  have ht := (one_lt_div hx).mpr h
  have hs : 1 < √(y/x) := by simpa only [sqrt_one] using sqrt_lt_sqrt zero_le_one ht
  have he := (dilation hx ht.le).1
  rw [div_mul_cancel₀ _ (ne_of_gt hx)] at he
  exact (lt_mul_of_one_lt_left (weight_pos hx) hs).trans_le he

theorem quotient : AntitoneOn (fun x => weight x / x) (Ioi 0) := by
  intro x hx y hy hxy
  have h := (dilation hx ((one_le_div hx).mpr hxy)).2
  rw [div_mul_cancel₀ _ (ne_of_gt hx), div_mul_eq_mul_div] at h
  rw [div_le_div_iff₀ hy hx, mul_comm (weight x)]
  exact (le_div_iff₀ hx).mp h

private theorem dist_bound (hx : 0 < x) (hy : 0 < y) (hxy : x ≤ y) :
    dist (weight x) (weight y) ≤ dist x y := by
  have h := (div_le_div_iff₀ hy hx).mp (quotient hx hy hxy)
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr
    (weight_strict.monotoneOn hx hy hxy)),abs_of_nonpos (sub_nonpos.mpr hxy)]
  apply le_of_mul_le_mul_left _ hx
  nlinarith only [h, mul_le_mul_of_nonneg_left (weight_le hx.le) (sub_nonneg.mpr hxy)]

theorem lipschitz : LipschitzOnWith 1 weight (Ioi 0) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  simp only [NNReal.coe_one,one_mul]
  rcases le_total x y with h | h
  · exact dist_bound hx hy h
  · rw [dist_comm,dist_comm x]
    exact dist_bound hy hx h

theorem duration_sum : Summable (fun j : ℕ => weight (2^j) / 2^j) := by
  refine profile.sums.congr fun j => ?_
  rw [dyadic,mul_div_cancel_left₀ _ (by positivity)]

theorem integrable : MeasureTheory.IntegrableOn (fun x => weight x / x^2) (Ioi 1) := by
  have hm : MonotoneOn weight (Ici 1) :=
    weight_strict.monotoneOn.mono (Ici_subset_Ioi.mpr zero_lt_one)
  simpa only [pow_zero] using (continuousTail_grid duration_sum one_lt_two
    (weight_pos zero_lt_one) hm (n := 0) (by simp)).1

private theorem compare (hx : 0 < x) (hy : 0 < y) (ht : x ≤ t*y) :
    weight x ≤ max 1 t * weight y := by
  have h₁ : 1 ≤ max 1 t := le_max_left _ _
  have h₂ := ht.trans (mul_le_mul_of_nonneg_right (le_max_right 1 t) hy.le)
  exact (weight_strict.monotoneOn hx (hx.trans_le h₂) h₂).trans (dilation hy h₁).2

theorem window : Window 2 profile weight := by
  intro V hV U hU
  refine ⟨(max 1 V⁻¹)⁻¹,by positivity,max 1 U,by positivity,?_⟩
  intro j x hx hx'
  have hx₀ := lt_of_lt_of_le (by positivity) hx
  rw [← dyadic]
  constructor
  · rw [inv_mul_le_iff₀ (by positivity : 0 < max 1 V⁻¹)]
    exact compare (by positivity) hx₀ ((le_inv_mul_iff₀ hV).mpr hx)
  · exact compare hx₀ (by positivity) hx'

theorem impossible {a : ℝ} (ha : 1 < a) {Q : Shift} (hw : Window a Q weight) :
    ¬Q.Good a := no_good_window ha dyadic hw

theorem not_admissible : ¬Admissible weight := by
  intro h
  obtain ⟨Q,hg,hw⟩ := h 2 one_lt_two
  exact impossible one_lt_two hw hg

#print axioms dyadic
#print axioms dilation
#print axioms doubling
#print axioms lipschitz
#print axioms duration_sum
#print axioms integrable
#print axioms window
#print axioms impossible
#print axioms not_admissible

end Kirchhoff.Sharp.Plateau
