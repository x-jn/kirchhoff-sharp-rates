module

public import Kirchhoff.Sharp.NecessaryVirialRoot
public import Kirchhoff.Sharp.NecessaryVirialEstimate
public import Kirchhoff.Sharp.NecessaryOscillationModes

@[expose] public section

/-!
# Excursions on both sides of the virial equilibrium

A small signed virial integral and a large unsigned departure cannot
hold together if a single wall confines the stiffness. This gives a
lower bound on both signs of the excursions about the same stiffness.
-/

noncomputable section
namespace Kirchhoff.Sharp.Virial

open Real Set Filter Necessary MeasureTheory
open scoped Topology

variable {X : Flow} {T t s a Δ L δ w ε y : ℝ}

private theorem one_wall (h : X.Valid T) (ht : t ∈ Ico 0 T) (hs : s ∈ Ico t T)
    (ha : 1 ≤ a) (hL : L ∈ Icc a X.C)
    (hr : residual a Δ L = 0) (hδ : 0 ≤ δ)
    (hw : (∀ r ∈ Icc t s, X.c r ≤ L+δ) ∨ (∀ r ∈ Icc t s, L-δ ≤ X.c r)) :
    2*√L*centerDeparture X L t s ≤
      (s-t)*(6*X.C*δ) + |∫ v in t..s, residual a Δ (X.c v)| := by
  have hc := (stiffness_continuous h).mono
    (show Icc t s ⊆ Ico 0 T from fun _ hv => ⟨ht.1.trans hv.1,hv.2.trans_lt hs.2⟩)
  have hi : IntervalIntegrable (fun r => 2*√L*(|X.c r-L|/√L)) volume t s :=
    (continuousOn_const.mul ((hc.sub continuousOn_const).abs.div_const _)).intervalIntegrable_of_Icc
      hs.1
  have hg : IntervalIntegrable (fun r => residual a Δ (X.c r)) volume t s :=
    ((show Continuous (residual a Δ) by unfold residual; fun_prop).comp_continuousOn hc)
      |>.intervalIntegrable_of_Icc hs.1
  have hb : IntervalIntegrable (fun _ => 6*X.C*δ) volume t s := intervalIntegrable_const
  have hx (r : ℝ) (hv : r ∈ Icc t s) : X.c r ∈ Icc 1 X.C := by
    have hr' : r ∈ Ico 0 T := ⟨ht.1.trans hv.1,hv.2.trans_lt hs.2⟩
    exact ⟨h.lower _ hr',h.upper _ hr'⟩
  rw [centerDeparture,← intervalIntegral.integral_const_mul]
  rcases hw with hw|hw
  · have hu (r : ℝ) (hv : r ∈ Icc t s) :=
      (wall ha hL hr (hx r hv) hδ).1 (hw r hv)
    have hm := intervalIntegral.integral_mono_on hs.1 hi (hb.add hg) hu
    simp only [intervalIntegral.integral_add hb hg,
      intervalIntegral.integral_const,smul_eq_mul] at hm
    exact hm.trans (add_le_add le_rfl (le_abs_self _))
  · have hu (r : ℝ) (hv : r ∈ Icc t s) :=
      (wall ha hL hr (hx r hv) hδ).2 (hw r hv)
    have hm := intervalIntegral.integral_mono_on hs.1 hi (hb.sub hg) hu
    simp only [intervalIntegral.integral_sub hb hg,
      intervalIntegral.integral_const,smul_eq_mul] at hm
    apply hm.trans
    linarith only [neg_le_abs (∫ v in t..s, residual a Δ (X.c v))]

theorem both_walls (h : X.Valid T) (hy : y ∈ Ioo 0 T) (hs : s ∈ Ioo (T-y) T)
    (ha : 1 ≤ a) (hL : L ∈ Icc a X.C) (hr : residual a Δ L = 0) (hδ : 0 ≤ δ)
    (hd : w*y < centerDeparture X L (T-y) s)
    (he : |∫ v in (T-y)..s, residual a Δ (X.c v)| < ε*y)
    (hb : 6*X.C*δ + ε ≤ 2*√L*w) :
    (∃ r ∈ Icc (T-y) s, X.c r < L-δ) ∧ (∃ r ∈ Icc (T-y) s, L+δ < X.c r) := by
  have ht : T-y ∈ Ico 0 T := ⟨(sub_pos.mpr hy.2).le,sub_lt_self _ hy.1⟩
  have hl := zero_lt_one.trans_le (ha.trans hL.1)
  have hC := zero_lt_one.trans_le h.C_ge
  have hh : y * (6*X.C*δ) + ε*y < 2*√L*centerDeparture X L (T-y) s := by
    linarith only [mul_le_mul_of_nonneg_right hb hy.1.le,
      mul_lt_mul_of_pos_left hd (show 0 < 2*√L by positivity)]
  have hn : ¬ ((∀ r ∈ Icc (T-y) s, X.c r ≤ L+δ) ∨
      (∀ r ∈ Icc (T-y) s, L-δ ≤ X.c r)) := by
    intro hw
    have hw' := one_wall h ht ⟨hs.1.le,hs.2⟩ ha hL hr hδ hw
    have hx := mul_le_mul_of_nonneg_right (show s-(T-y) ≤ y by linarith only [hs.2])
      (show 0 ≤ 6*X.C*δ by positivity)
    exact hh.not_ge (hw'.trans (add_le_add hx he.le))
  constructor
  · by_contra! hx
    exact hn (Or.inr hx)
  · by_contra! hx
    exact hn (Or.inl hx)

#print axioms both_walls

end Kirchhoff.Sharp.Virial
