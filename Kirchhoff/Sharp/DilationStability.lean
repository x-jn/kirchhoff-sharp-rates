module

public import Kirchhoff.Sharp.DilationTail
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

/-!
# When multiplicative errors survive inversion

For an eventually positive, nondecreasing weight with finite tail, the
inverse of the tail is stable under halving precisely when some dilation
has a strict sublinear upper bound. Equivalently, the tail is comparable
to the local ratio. The necessity does not use a choice of schedule.
-/

noncomputable section
namespace Kirchhoff.Sharp.Dilation

open Set Filter MeasureTheory
open scoped Topology

structure FiniteTail (φ : ℝ → ℝ) (X : ℝ) : Prop where
  start : 0 < X
  initial : 0 < φ X
  mono : MonotoneOn φ (Ici X)
  finite : IntegrableOn (fun t => φ t / t^2) (Ioi X)

namespace FiniteTail

variable {φ : ℝ → ℝ} {X x h : ℝ} (H : FiniteTail φ X)

include H

theorem positive (hx : X ≤ x) : 0 < continuousTail φ x :=
  (continuousTail_restrict H.initial H.mono H.start le_rfl hx H.finite).2.1

theorem strict : StrictAntiOn (continuousTail φ) (Ici X) := by
  intro x hx y _ hxy
  have hx₀ := H.start.trans_le hx
  have hi := H.finite.mono_set (Ioi_subset_Ioi hx)
  have hs := (continuousTail_secant H.mono hx₀ hx hxy hi).1
  have hp := H.initial.trans_le (H.mono le_rfl hx hx)
  exact sub_pos.mp ((mul_pos (sub_pos.mpr (one_div_lt_one_div_of_lt hx₀ hxy)) hp).trans_le hs)

theorem solve (hh : h ∈ Ioc 0 (continuousTail φ X)) :
    X ≤ tailInverse φ X h ∧ continuousTail φ (tailInverse φ X h) = h := by
  have ht : Tendsto (continuousTail φ) atTop (𝓝 0) := tendsto_integral_Ioi_zero tendsto_id
  obtain ⟨y,hy,hy'⟩ := ((eventually_ge_atTop X).and (ht.eventually_lt_const hh.1)).exists
  have hi : IntegrableOn (fun t => φ t / t^2) (Icc X y) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact H.finite.mono_set Ioc_subset_Ioi_self
  have hc : ContinuousOn (continuousTail φ) (Icc X y) := by
    apply (continuousOn_const (c := continuousTail φ X) |>.sub
      (intervalIntegral.continuousOn_primitive hi)).congr
    intro z hz
    apply eq_sub_iff_add_eq.mpr
    rw [add_comm,continuousTail,continuousTail,← setIntegral_union
      Ioc_disjoint_Ioi_same measurableSet_Ioi (H.finite.mono_set Ioc_subset_Ioi_self)
      (H.finite.mono_set (Ioi_subset_Ioi hz.1)),Ioc_union_Ioi_eq_Ioi hz.1]
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc' hy hc
    (show h ∈ Icc (continuousTail φ y) (continuousTail φ X) from ⟨hy'.le,hh.2⟩)
  exact Function.invFunOn_pos (s := Ici X) (f := continuousTail φ) (b := h) ⟨z,hz.1,he⟩

private theorem local_bound_of_stable
    (hs : ∃ A > (1:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ),
      tailInverse φ X (h/2) ≤ A * tailInverse φ X h) :
    ∃ C > 0, ∀ᶠ x in atTop, continuousTail φ x ≤ C * (φ x / x) := by
  obtain ⟨A,hA,hs⟩ := hs
  have hA₀ := zero_lt_one.trans hA
  have ht : Tendsto (continuousTail φ) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_integral_Ioi_zero tendsto_id,?_⟩
    filter_upwards [eventually_ge_atTop X] with x hx using H.positive hx
  obtain ⟨Y,hY⟩ := eventually_atTop.1 (ht.eventually hs)
  refine ⟨A-1,sub_pos.mpr hA,?_⟩
  filter_upwards [eventually_ge_atTop (A * max X Y)] with y hy
  let x := y / A
  have hx : max X Y ≤ x := (le_div_iff₀ hA₀).mpr (by rwa [mul_comm])
  have hxX := (le_max_left X Y).trans hx
  have hx₀ := H.start.trans_le hxX
  have he : A * x = y := mul_div_cancel₀ _ hA₀.ne'
  have hxy : x < y := (lt_mul_of_one_lt_left hx₀ hA).trans_eq he
  have hi := H.finite.mono_set (Ioi_subset_Ioi hxX)
  have hu := (continuousTail_restrict H.initial H.mono H.start le_rfl hxX H.finite).2
  obtain ⟨hz,hz'⟩ := H.solve (show continuousTail φ x / 2 ∈ Ioc 0 (continuousTail φ X)
    from ⟨half_pos hu.1,(half_le_self hu.1.le).trans hu.2⟩)
  have hs' := hY x ((le_max_right X Y).trans hx)
  rw [show tailInverse φ X (continuousTail φ x) = x from
    H.strict.injOn.leftInvOn_invFunOn hxX,he] at hs'
  have hsmall := (H.strict.antitoneOn hz (hxX.trans hxy.le) hs').trans_eq hz'
  have hd := (continuousTail_secant H.mono hx₀ hxX hxy hi).2
  apply le_trans (show continuousTail φ y ≤ (1/x-1/y) * φ y by linarith)
  have hy₀ := hx₀.trans hxy
  dsimp [x]
  exact le_of_eq (by field_simp)

private theorem upper_of_local_bound
    (hc : ∃ C > 0, ∀ᶠ x in atTop, continuousTail φ x ≤ C * (φ x / x)) :
    ∃ b D Y, Upper φ b D Y := by
  obtain ⟨C,hC,hc⟩ := hc
  obtain ⟨Y,hY⟩ := eventually_atTop.1 ((eventually_ge_atTop X).and hc)
  have hYX := (hY Y le_rfl).1
  have hY₀ := H.start.trans_le hYX
  obtain ⟨n,hn⟩ := exists_nat_gt (2*C^2)
  have hn₀ : 0 < (n:ℝ) := lt_trans (by positivity) hn
  have hb : (1:ℝ) < 2^n := one_lt_pow₀ one_lt_two (by exact_mod_cast hn₀.ne')
  have hD : 2*C^2/(n:ℝ) < 1 := (div_lt_one hn₀).mpr hn
  refine ⟨2^n, 2^n * (2*C^2/(n:ℝ)), Y, hb, by positivity,
    mul_lt_of_lt_one_right (by positivity) hD, hY₀, H.initial.trans_le (H.mono le_rfl hYX hYX),
    H.mono.mono (Ici_subset_Ici.mpr hYX), ?_⟩
  intro x hx
  have hx₀ := hY₀.trans_le hx
  have hstep (k : ℕ) :
      k * continuousTail φ (2^k*x) ≤
        2*C*(continuousTail φ x - continuousTail φ (2^k*x)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      let y := 2^k*x
      have hy : Y ≤ y := hx.trans (le_mul_of_one_le_left hx₀.le (one_le_pow₀ one_le_two))
      have hyX := hYX.trans hy
      have hy₀ := hY₀.trans_le hy
      have hy₂ : y < 2*y := by linarith
      have hi := H.finite.mono_set (Ioi_subset_Ioi hyX)
      have hl := (continuousTail_secant H.mono hy₀ hyX hy₂ hi).1
      have hloc : continuousTail φ y ≤ 2*C*(continuousTail φ y - continuousTail φ (2*y)) := by
        apply (hY y hy).2.trans
        apply le_trans _ (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2*C))
        exact le_of_eq (by field_simp; ring)
      have hdec := (H.strict hyX (hyX.trans hy₂.le) hy₂).le
      rw [Nat.cast_succ,pow_succ',mul_assoc]
      change (k+1 : ℝ) * continuousTail φ (2*y) ≤ 2*C*(continuousTail φ x - continuousTail φ (2*y))
      change (k:ℝ) * continuousTail φ y ≤ 2*C*(continuousTail φ x - continuousTail φ y) at ih
      linarith [mul_le_mul_of_nonneg_left hdec (Nat.cast_nonneg (α := ℝ) k)]
  have hz := hYX.trans (hx.trans (le_mul_of_one_le_left hx₀.le hb.le))
  have hz₀ := H.start.trans_le hz
  have hlo := continuousTail_lower H.initial H.mono hz₀ hz (H.finite.mono_set (Ioi_subset_Ioi hz))
  have hs : n * (φ (2^n*x)/(2^n*x)) ≤ 2*C*(C*(φ x/x)) :=
    (mul_le_mul_of_nonneg_left hlo hn₀.le).trans ((hstep n).trans
      (mul_le_mul_of_nonneg_left ((sub_le_self _ (H.positive hz).le).trans (hY x hx).2)
        (by positivity)))
  field_simp at hs ⊢
  linarith

private theorem stable_of_upper (hu : ∃ b D Y, Upper φ b D Y) :
    ∃ A > (1:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ), tailInverse φ X (h/2) ≤ A * tailInverse φ X h := by
  obtain ⟨b,D,Y,G⟩ := hu
  obtain ⟨C,hC,ht⟩ := G.tail
  obtain ⟨A,_,hsep⟩ := G.separation (show 0 < 1 / (2*C) by positivity)
  let B := max A 2
  have hB : 1 < B := one_lt_two.trans_le (le_max_right _ _)
  refine ⟨B,hB,?_⟩
  have hz := le_max_left X Y
  filter_upwards [Ioc_mem_nhdsGT (H.positive hz)] with h hh
  have hh' := hh.2.trans (H.strict.antitoneOn le_rfl hz hz)
  obtain ⟨hx,he⟩ := H.solve (show h ∈ Ioc 0 (continuousTail φ X) from ⟨hh.1,hh'⟩)
  obtain ⟨hy,he'⟩ := H.solve (show h/2 ∈ Ioc 0 (continuousTail φ X) from
    ⟨half_pos hh.1,(half_le_self hh.1.le).trans hh'⟩)
  let x := tailInverse φ X h
  have hxY : Y ≤ x := by
    apply (le_max_right X Y).trans
    by_contra! hlt
    exact (H.strict hx hz hlt).not_ge (he.trans_le hh.2)
  have hx₀ := H.start.trans_le hx
  have hxb : x ≤ B*x := le_mul_of_one_le_left hx₀.le hB.le
  have hs := hsep x hxY (B*x) (mul_le_mul_of_nonneg_right (le_max_left A 2) hx₀.le)
  have hsmall : continuousTail φ (B*x) ≤ h/2 := by
    apply (ht _ (hxY.trans hxb)).2.2.trans
    apply (mul_le_mul_of_nonneg_left hs.le hC.le).trans
    have hlo := (ht x hxY).2.1.trans_eq he
    field_simp
    exact hlo
  by_contra! hlt
  exact (H.strict (hx.trans hxb) hy hlt).not_ge (hsmall.trans_eq he'.symm)

/-- Doubling of the exact inverse near zero characterizes the entire
upper-dilation class, with freedom to choose the base and starting point. -/
theorem stable_iff :
    (∃ A > (1:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ), tailInverse φ X (h/2) ≤ A * tailInverse φ X h) ↔
    ∃ b D Y, Upper φ b D Y :=
  ⟨fun hs => H.upper_of_local_bound (H.local_bound_of_stable hs), H.stable_of_upper⟩

/-- An equivalent local test that uses only the forward integral. -/
theorem local_iff :
    (∃ C > 0, ∀ᶠ x in atTop, continuousTail φ x ≤ C * (φ x / x)) ↔
    ∃ b D Y, Upper φ b D Y := by
  refine ⟨H.upper_of_local_bound,?_⟩
  rintro ⟨b,D,Y,G⟩
  obtain ⟨C,hC,ht⟩ := G.tail
  exact ⟨C,hC,(eventually_ge_atTop Y).mono fun x hx => (ht x hx).2.2⟩

/-- A finite ratio limit at even one base decides stability. A limit
equal to the base rules it out for every choice of upper dilation. -/
theorem ratio_iff {a q : ℝ} (ha : 1 < a)
    (ht : Tendsto (fun x => φ (a*x) / φ x) atTop (𝓝 q)) :
    (∃ A > (1:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ), tailInverse φ X (h/2) ≤ A * tailInverse φ X h) ↔
    q < a := by
  rw [H.stable_iff]
  have ha₀ := zero_lt_one.trans ha
  have hp {x : ℝ} (hx : X ≤ x) := H.initial.trans_le (H.mono le_rfl hx hx)
  constructor
  · rintro ⟨b,D,Y,G⟩
    obtain ⟨B,_,hs⟩ := G.separation (show (0:ℝ) < 1/2 by norm_num)
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt B ha
    have hpow (k : ℕ) : Tendsto (fun x => φ (a^k*x) / φ x) atTop (𝓝 (q^k)) := by
      induction k with
      | zero =>
        rw [pow_zero]
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop X] with x hx
        simp [div_self (hp hx).ne']
      | succ k ih =>
        have hy : Tendsto (fun x : ℝ => a^k*x) atTop atTop :=
          tendsto_id.const_mul_atTop (pow_pos ha₀ k)
        rw [pow_succ' q]
        apply ((ht.comp hy).mul ih).congr'
        filter_upwards [hy.eventually (eventually_ge_atTop X)] with x hx
        have hne := (hp hx).ne'
        simp only [Function.comp_apply,pow_succ',mul_assoc]
        exact div_mul_div_cancel₀ hne
    by_contra! hq
    have hna := pow_pos ha₀ n
    have hl := (half_lt_self hna).trans_le (pow_le_pow_left₀ ha₀.le hq n)
    obtain ⟨x,hx,hx'⟩ := ((eventually_ge_atTop Y).and
      ((hpow n).eventually (eventually_gt_nhds hl))).exists
    have hx₀ := G.start.trans_le hx
    have hpx := G.positive hx
    have hu := hs x hx (a^n*x) (mul_le_mul_of_nonneg_right hn.le hx₀.le)
    field_simp at hu hx'
    linarith
  · intro hq
    obtain ⟨D,hD,hD'⟩ := exists_between (max_lt ha₀ hq)
    obtain ⟨Y,hY⟩ := eventually_atTop.mp ((eventually_ge_atTop X).and
      (ht.eventually_lt_const ((le_max_right 0 q).trans_lt hD)))
    have hy := (hY Y le_rfl).1
    refine ⟨a,D,Y,ha,(le_max_left 0 q).trans_lt hD,hD',H.start.trans_le hy,hp hy,
      H.mono.mono (Ici_subset_Ici.mpr hy),?_⟩
    intro x hx
    exact (div_le_iff₀ (hp (hy.trans hx))).mp (hY x hx).2.le

#print axioms ratio_iff
#print axioms stable_iff
#print axioms local_iff

end FiniteTail
end Kirchhoff.Sharp.Dilation
