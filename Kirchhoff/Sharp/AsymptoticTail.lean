module

public import Kirchhoff.Sharp.AsymptoticFrequency
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Order.SuccPred.IntervalSucc

@[expose] public section

/-!
# The continuous spectral tail

Geometric shells compare the integral of φ(y)/y² with discrete clocks. The
upper bound starts at the *next* grid point. This preserves the constants
needed to pass from short peak intervals to the instantaneous norm itself.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter MeasureTheory Necessary
open scoped Topology Function

variable {T r a x₀ x N : ℝ} {φ : ℝ → ℝ} {n : ℕ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

/-- The continuous clock. All uses below come with integrability. -/
def continuousTail (φ : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in Ioi x, φ y / y^2

private theorem shell (hm : MonotoneOn φ (Ici x₀)) (ha : 1 < a)
    (hx : 0 < x) (h : x₀ ≤ x) :
    IntegrableOn (fun y => φ y / y^2) (Ioc x (a*x)) ∧
    (1 - 1/a) * (φ x / x) ≤ ∫ y in Ioc x (a*x), φ y / y^2 ∧
    (∫ y in Ioc x (a*x), φ y / y^2) ≤ (a-1) * (φ (a*x) / (a*x)) := by
  have ha' := zero_lt_one.trans ha
  have h₀ := le_mul_of_one_le_left hx.le ha.le
  have hc : ContinuousOn (fun y : ℝ => (y^2)⁻¹) (Icc x (a*x)) :=
    (continuousOn_id.pow 2).inv₀ (fun _ hy => (pow_pos (hx.trans_le hy.1) _).ne')
  have hφ : IntegrableOn φ (Icc x (a*x)) :=
    (hm.mono (show Icc x (a*x) ⊆ Ici x₀ from fun _ hy => h.trans hy.1)).integrableOn_isCompact isCompact_Icc
  have hi := (hφ.mul_continuousOn hc isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hfun : ∀ y ∈ uIcc x (a*x), HasDerivAt (fun z : ℝ => -z⁻¹) ((y^2)⁻¹) y := by
    rw [uIcc_of_le h₀]
    intro y hy
    have hd := (hasDerivAt_inv (hx.trans_le hy.1).ne').neg
    rw [neg_neg] at hd
    exact hd
  have he : (∫ y in Ioc x (a*x), (y^2)⁻¹) = x⁻¹ - (a*x)⁻¹ := by
    rw [← intervalIntegral.integral_of_le h₀, intervalIntegral.integral_eq_sub_of_hasDerivAt
      hfun (hc.intervalIntegrable_of_Icc h₀)]
    ring
  have hj := hc.integrableOn_Icc (μ := volume)
  have hk : Integrable (fun y : ℝ => (y^2)⁻¹) (volume.restrict (Ioc x (a*x))) :=
    hj.mono_set Ioc_subset_Icc_self
  simp only [div_eq_mul_inv]
  refine ⟨hi, ?_, ?_⟩
  · have hb := setIntegral_mono_on (hk.const_mul (φ x)) hi measurableSet_Ioc
      (fun y hy => mul_le_mul_of_nonneg_right (hm h (h.trans hy.1.le) hy.1.le)
        (inv_nonneg.mpr (sq_nonneg y)))
    rw [integral_const_mul, he] at hb
    exact le_trans (le_of_eq (by field_simp)) hb
  · have hb := setIntegral_mono_on hi (hk.const_mul (φ (a*x))) measurableSet_Ioc
      (fun y hy => mul_le_mul_of_nonneg_right (hm (h.trans hy.1.le) (h.trans h₀) hy.2)
        (inv_nonneg.mpr (sq_nonneg y)))
    rw [integral_const_mul, he] at hb
    exact hb.trans_eq (by field_simp)

private theorem grid_partition (ha : 1 < a) (hN : 0 < N) :
    let X (j : ℕ) := a^j*N
    let S (j : ℕ) := Ioc (X j) (X (j+1))
    Pairwise (Disjoint on S) ∧ ⋃ j, S j = Ioi N := by
  let X (j : ℕ) := a^j*N
  have hX : Monotone X := fun _ _ h => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha.le h) hN.le
  have ht : Tendsto X atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt ha).atTop_mul_const hN
  refine ⟨hX.pairwise_disjoint_on_Ioc_succ, ?_⟩
  have he := iUnion_Ioc_map_succ_eq_Ioi (f := X) (fun j => hX bot_le)
    (not_bddAbove_of_tendsto_atTop ht)
  change (⋃ j, Ioc (X j) (X (j+1))) = Ioi (X 0) at he
  simpa only [X, pow_zero, one_mul] using he

/-- The bounds work even for weights with jumps. In particular the
continuous tail is a finite integral on every sufficiently late grid point. -/
theorem continuousTail_shells (hs : Summable (fun k : ℕ => φ (a^k*N) / (a^k*N)))
    (ha : 1 < a) (hp : 0 < φ x₀) (hm : MonotoneOn φ (Ici x₀)) (hN : 0 < N) (hn : x₀ ≤ N) :
    IntegrableOn (fun y => φ y / y^2) (Ioi N) ∧
    (1 - 1/a) * (∑' j : ℕ, φ (a^j*N) / (a^j*N)) ≤ continuousTail φ N ∧
    continuousTail φ N ≤ (a-1) * (∑' j : ℕ, φ (a^(j+1)*N) / (a^(j+1)*N)) := by
  let X (j : ℕ) := a^j*N
  let S (j : ℕ) := Ioc (X j) (X (j+1))
  let f (y : ℝ) := φ y / y^2
  let Z (j : ℕ) := ∫ y in S j, f y
  have hx (j : ℕ) : x₀ ≤ X j := hn.trans (le_mul_of_one_le_left hN.le (one_le_pow₀ ha.le))
  have he (j : ℕ) : X (j+1) = a*X j := by
    unfold X
    rw [pow_succ', mul_assoc]
  have hX (j : ℕ) := mul_pos (pow_pos (zero_lt_one.trans ha) j) hN
  have hshell (j : ℕ) : IntegrableOn f (S j) ∧
      (1-1/a) * (φ (X j)/X j) ≤ Z j ∧ Z j ≤ (a-1) * (φ (X (j+1))/X (j+1)) := by
    unfold Z S
    rw [he]
    exact shell hm ha (hX j) (hx j)
  have hpos (j : ℕ) (y : ℝ) (hy : y ∈ S j) : 0 ≤ f y := by
    have h := (hx j).trans hy.1.le
    exact div_nonneg (hp.le.trans (hm le_rfl h h)) (sq_nonneg y)
  have hi : Summable (fun j : ℕ => φ (X (j+1)) / X (j+1)) :=
    (summable_nat_add_iff 1).mpr hs
  have hZ : Summable Z := Summable.of_nonneg_of_le
    (fun j => setIntegral_nonneg measurableSet_Ioc (hpos j)) (fun j => (hshell j).2.2)
    (hi.mul_left (a-1))
  have habs : Summable (fun j => ∫ y in S j, ‖f y‖) :=
    hZ.congr fun j => setIntegral_congr_fun measurableSet_Ioc
      (fun y hy => (Real.norm_of_nonneg (hpos j y hy)).symm)
  have hI := integrableOn_iUnion_of_summable_integral_norm (fun j => (hshell j).1) habs
  obtain ⟨hd, hu⟩ := grid_partition ha hN
  have hsum : continuousTail φ N = ∑' j, Z j := by
    unfold continuousTail
    rw [← hu]
    exact integral_iUnion (fun _ => measurableSet_Ioc) hd hI
  refine ⟨?_, ?_, ?_⟩
  · rw [← hu]
    exact hI
  · rw [hsum, ← tsum_mul_left]
    exact (hs.mul_left _).tsum_le_tsum
      (fun j => (hshell j).2.1) hZ
  · rw [hsum]
    apply (hZ.tsum_le_tsum (fun j => (hshell j).2.2) (hi.mul_left _)).trans_eq
    rw [tsum_mul_left]

/-- Restricting an integrable tail to a later point preserves positivity
and can only decrease the integral. -/
theorem continuousTail_restrict {y : ℝ} (hp : 0 < φ x₀) (hm : MonotoneOn φ (Ici x₀))
    (hx : 0 < x) (h : x₀ ≤ x) (hy : x ≤ y)
    (hi : IntegrableOn (fun z => φ z / z^2) (Ioi x)) :
    IntegrableOn (fun z => φ z / z^2) (Ioi y) ∧
      0 < continuousTail φ y ∧ continuousTail φ y ≤ continuousTail φ x := by
  let f (z : ℝ) := φ z / z^2
  have hpos {v : ℝ} (hv : x₀ ≤ v) : 0 ≤ᵐ[volume.restrict (Ioi v)] f :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun z hz =>
      have h₀ := hv.trans hz.le
      div_nonneg (hp.le.trans (hm le_rfl h₀ h₀)) (sq_nonneg z)
  have hsub := Ioi_subset_Ioi hy
  have hj := hi.mono_set hsub
  have hy' := hx.trans_le hy
  have hp' := hp.trans_le (hm le_rfl (h.trans hy) (h.trans hy))
  have hs := shell hm (show (1:ℝ) < 2 by norm_num) hy' (h.trans hy)
  have h₂ : (0:ℝ) < 1 - 1/2 := by norm_num
  refine ⟨hj, ?_, setIntegral_mono_set hi (hpos h) (Eventually.of_forall hsub)⟩
  apply ((mul_pos h₂ (div_pos hp' hy')).trans_le hs.2.1).trans_le
  exact setIntegral_mono_set hj (hpos (h.trans hy)) (Eventually.of_forall Ioc_subset_Ioi_self)

/-- Integral comparison at any positive starting frequency on the
increasing part of the weight. -/
theorem continuousTail_bounds (hs : Summable (fun j : ℕ => φ (a^j*N) / (a^j*N)))
    (ha : 1 < a) (hp : 0 < φ x₀) (hm : MonotoneOn φ (Ici x₀)) (hN : 0 < N) (hn : x₀ ≤ N) :
    IntegrableOn (fun y => φ y / y^2) (Ioi N) ∧
    (1 - 1/a) * (∑' j : ℕ, φ (a^j*N) / (a^j*N)) ≤ continuousTail φ N ∧
    continuousTail φ N ≤ (a-1) * (∑' j : ℕ, φ (a^j*N) / (a^j*N)) := by
  obtain ⟨hi,hl,hu⟩ := continuousTail_shells hs ha hp hm hN hn
  refine ⟨hi,hl,hu.trans (mul_le_mul_of_nonneg_left ?_ (sub_pos.mpr ha).le)⟩
  have h := hs.tsum_eq_zero_add
  simp only [pow_zero, one_mul] at h
  exact (le_add_of_nonneg_left (div_nonneg (hp.le.trans (hm le_rfl hn hn)) hN.le)).trans_eq h.symm

theorem continuousTail_grid (hs : Summable (fun k : ℕ => φ (a^k) / a^k))
    (ha : 1 < a) (hp : 0 < φ x₀) (hm : MonotoneOn φ (Ici x₀)) (hn : x₀ ≤ a^n) :
    IntegrableOn (fun y => φ y / y^2) (Ioi (a^n)) ∧
    (1 - 1/a) * gridTail φ a n ≤ continuousTail φ (a^n) ∧
    continuousTail φ (a^n) ≤ (a-1) * gridTail φ a (n+1) := by
  have hs' : Summable (fun j : ℕ => φ (a^j*a^n) / (a^j*a^n)) := by
    simpa only [pow_add] using (summable_nat_add_iff n).mpr hs
  simpa only [gridTail, ← pow_add, Nat.add_assoc, Nat.add_comm 1 n] using
    continuousTail_shells hs' ha hp hm (pow_pos (zero_lt_one.trans ha) n) hn


/-- Geometric summation characterizes the integral at every starting
point on the positive monotone tail, with arbitrary real dilation. -/
theorem integrableOn_iff_summable_grid (ha : 1 < a) (hp : 0 < φ x₀)
    (hm : MonotoneOn φ (Ici x₀)) (hN : 0 < N) (hn : x₀ ≤ N) :
    IntegrableOn (fun y => φ y / y^2) (Ioi N) ↔
      Summable (fun k : ℕ => φ (a^k*N) / (a^k*N)) := by
  refine ⟨fun hi => ?_, fun hs => (continuousTail_bounds hs ha hp hm hN hn).1⟩
  obtain ⟨hd,hu⟩ := grid_partition ha hN
  rw [← hu] at hi
  have hsum := (hasSum_integral_iUnion (fun _ => measurableSet_Ioc) hd hi).summable
  have h₁ := sub_pos.mpr (div_lt_self one_pos ha)
  apply (summable_mul_left_iff h₁.ne').mp
  have hx (k : ℕ) : x₀ ≤ a^k*N :=
    hn.trans (le_mul_of_one_le_left hN.le (one_le_pow₀ ha.le))
  have hx' (k : ℕ) := mul_pos (pow_pos (zero_lt_one.trans ha) k) hN
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg h₁.le (div_nonneg (hp.le.trans (hm le_rfl (hx k) (hx k))) (hx' k).le))
    ?_ hsum
  intro k
  simp only [pow_succ' a k, mul_assoc]
  exact (shell hm ha (hx' k) (hx k)).2.1

/-- Bounds on an arbitrary finite difference of the integral. -/
theorem continuousTail_secant {y : ℝ} (hm : MonotoneOn φ (Ici x₀))
    (hx : 0 < x) (h : x₀ ≤ x) (hy : x < y)
    (hi : IntegrableOn (fun z => φ z / z^2) (Ioi x)) :
    (1/x - 1/y) * φ x ≤ continuousTail φ x - continuousTail φ y ∧
    continuousTail φ x - continuousTail φ y ≤ (1/x - 1/y) * φ y := by
  have hy' := hx.trans hy
  obtain ⟨_, hl, hu⟩ := shell hm ((one_lt_div hx).mpr hy) hx h
  rw [div_mul_cancel₀ _ hx.ne'] at hl hu
  have he : continuousTail φ x - continuousTail φ y =
      ∫ z in Ioc x y, φ z / z^2 := by
    rw [sub_eq_iff_eq_add, continuousTail, continuousTail,
      ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hy.le)),
      Ioc_union_Ioi_eq_Ioi hy.le]
  rw [he]
  exact ⟨(le_of_eq (by field_simp)).trans hl, hu.trans_eq (by field_simp)⟩

/-- The constant minorant of the weight integrates exactly. -/
theorem continuousTail_lower (hp : 0 < φ x₀) (hm : MonotoneOn φ (Ici x₀))
    (hx : 0 < x) (h : x₀ ≤ x)
    (hi : IntegrableOn (fun z => φ z / z^2) (Ioi x)) :
    φ x / x ≤ continuousTail φ x := by
  have ht : Tendsto (fun a : ℝ => (1-1/a) * (φ x / x)) atTop (𝓝 (φ x / x)) := by
    simpa only [one_div, sub_zero, one_mul] using
      (tendsto_inv_atTop_zero.const_sub (1:ℝ)).mul_const (φ x / x)
  apply le_of_tendsto ht
  filter_upwards [eventually_gt_atTop (1:ℝ)] with a ha
  have hpos : 0 ≤ᵐ[volume.restrict (Ioi x)] fun y => φ y / y^2 :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun y hy =>
      div_nonneg (hp.le.trans (hm le_rfl (h.trans hy.le) (h.trans hy.le))) (sq_nonneg y)
  exact (shell hm ha hx h).2.1.trans
    (setIntegral_mono_set hi hpos (Eventually.of_forall Ioc_subset_Ioi_self))

#print axioms integrableOn_iff_summable_grid
#print axioms continuousTail_secant
#print axioms continuousTail_lower
#print axioms continuousTail_bounds
#print axioms continuousTail_grid

end Kirchhoff.Sharp
