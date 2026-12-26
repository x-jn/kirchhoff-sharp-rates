module

public import Kirchhoff.Sharp.DilationNecessary
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# An exact inverse of the integrated spectral tail

On the eventual monotonicity interval the tail integral is continuous
and strictly decreasing even for a discontinuous weight. Its ordinary
inverse is comparable to the generalized inverse of the local ratio.
-/

noncomputable section
namespace Kirchhoff.Sharp.Dilation

open Set Filter MeasureTheory
open scoped Topology

def tailInverse (φ : ℝ → ℝ) (X : ℝ) : ℝ → ℝ :=
  Function.invFunOn (continuousTail φ) (Ici X)

namespace Upper

variable {φ : ℝ → ℝ} {b D X x y h : ℝ} (H : Upper φ b D X)
include H

theorem tail_positive (hx : X ≤ x) : 0 < continuousTail φ x := by
  obtain ⟨_,_,ht⟩ := H.tail
  exact (div_pos (H.positive hx) (H.start.trans_le hx)).trans_le (ht x hx).2.1

theorem tail_strict : StrictAntiOn (continuousTail φ) (Ici X) := by
  obtain ⟨_,_,ht⟩ := H.tail
  intro x hx y _ hxy
  have hx₀ := H.start.trans_le hx
  have hdiff := (continuousTail_secant H.mono hx₀ hx hxy (ht x hx).1).1
  exact sub_pos.mp ((mul_pos (sub_pos.mpr (one_div_lt_one_div_of_lt hx₀ hxy))
    (H.positive hx)).trans_le hdiff)

theorem tail_continuous (y : ℝ) : ContinuousOn (continuousTail φ) (Icc X y) := by
  obtain ⟨_,_,ht⟩ := H.tail
  have hi := (ht X le_rfl).1
  have hi' : IntegrableOn (fun t => φ t / t^2) (Icc X y) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact hi.mono_set Ioc_subset_Ioi_self
  apply (continuousOn_const (c := continuousTail φ X) |>.sub
    (intervalIntegral.continuousOn_primitive hi')).congr
  intro x hx
  apply eq_sub_iff_add_eq.mpr
  rw [add_comm,continuousTail,continuousTail,← setIntegral_union
    Ioc_disjoint_Ioi_same measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self)
    (hi.mono_set (Ioi_subset_Ioi hx.1)),Ioc_union_Ioi_eq_Ioi hx.1]

theorem tail_solve (hh : h ∈ Ioc 0 (continuousTail φ X)) :
    X ≤ tailInverse φ X h ∧ continuousTail φ (tailInverse φ X h) = h := by
  obtain ⟨C,hC,ht⟩ := H.tail
  have hx := div_pos H.initial H.start
  obtain ⟨A,hA,hs⟩ := H.separation (div_pos hh.1 (mul_pos hC hx))
  have hAX := le_mul_of_one_le_left H.start.le hA
  have hsmall : continuousTail φ (A*X) ≤ h := by
    apply (ht _ hAX).2.2.trans
    apply (mul_le_mul_of_nonneg_left (hs X le_rfl (A*X) le_rfl).le hC.le).trans_eq
    have hX := H.start
    have hφ := H.initial
    field_simp
  obtain ⟨x,hx',he⟩ := intermediate_value_Icc' hAX (H.tail_continuous _)
    (show h ∈ Icc (continuousTail φ (A*X)) (continuousTail φ X) from ⟨hsmall,hh.2⟩)
  exact Function.invFunOn_pos (s := Ici X) (f := continuousTail φ) (b := h) ⟨x,hx'.1,he⟩

theorem tail_unique (hx : X ≤ x) :
    tailInverse φ X (continuousTail φ x) = x :=
  H.tail_strict.injOn.leftInvOn_invFunOn hx

theorem tail_diverges : Tendsto (tailInverse φ X) (𝓝[>] 0) atTop := by
  apply tendsto_atTop.mpr
  intro z
  have hz := le_max_left X z
  filter_upwards [Ioc_mem_nhdsGT (H.tail_positive le_rfl),
    Ioo_mem_nhdsGT (H.tail_positive hz)] with h hh hh'
  obtain ⟨hx,he⟩ := H.tail_solve hh
  apply (le_max_right X z).trans
  by_contra! hlt
  exact hh'.2.not_ge ((H.tail_strict hx hz hlt).le.trans_eq he)

theorem tail_comparison :
    Comparable (𝓝[>] (0:ℝ)) (tailInverse φ X) (inverse φ) := by
  obtain ⟨C,hC,ht⟩ := H.tail
  apply H.invert H.tail_diverges (h := fun t => t)
  refine ⟨1,zero_lt_one,C,hC,?_⟩
  filter_upwards [Ioc_mem_nhdsGT (H.tail_positive le_rfl)] with h hh
  obtain ⟨hx,he⟩ := H.tail_solve hh
  rw [one_mul]
  exact ⟨(ht _ hx).2.1.trans_eq he,he.symm.trans_le (ht _ hx).2.2⟩

/-- Comparison constants in the time clock stay multiplicative on the
frequency scale under the strict upper dilation assumption. -/
theorem invert_tail {α : Type*} {l : Filter α} {x h : α → ℝ}
    (hx : Tendsto x l atTop) (hh : Tendsto h l (𝓝[>] 0))
    (hc : Comparable l h (fun t => continuousTail φ (x t))) :
    Comparable l x (fun t => tailInverse φ X (h t)) := by
  obtain ⟨C,hC,ht⟩ := H.tail
  refine Comparable.trans (H.invert hx (hc.trans ?_)) (H.tail_comparison.symm.comp hh)
  refine ⟨1,zero_lt_one,C,hC,?_⟩
  filter_upwards [hx.eventually (eventually_ge_atTop X)] with t h₀
  rw [one_mul]
  exact (ht _ h₀).2

end Upper

#print axioms Upper.tail_solve
#print axioms Upper.tail_unique
#print axioms Upper.tail_comparison
#print axioms Upper.invert_tail

end Kirchhoff.Sharp.Dilation
