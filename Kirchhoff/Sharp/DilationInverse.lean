module

public import Kirchhoff.Sharp.Dilation
public import Kirchhoff.Sharp.InverseBasic

@[expose] public section

/-!
# Inverting a clock with a strictly sublinear dilation bound

The ratio of the spectral weight to frequency may oscillate. We take
the supremum of its superlevel set. A uniform decrease across a large
enough dilation controls every crossing, without continuity assumptions.
-/

noncomputable section
namespace Kirchhoff.Sharp.Dilation

open Filter Set
open scoped Topology

def levelSet (φ : ℝ → ℝ) (h : ℝ) : Set ℝ := {x | 1 ≤ x ∧ h ≤ φ x / x}

def inverse (φ : ℝ → ℝ) (h : ℝ) : ℝ := sSup (levelSet φ h)

/-- The upper half of the dilation criterion suffices for inversion. -/
structure Upper (φ : ℝ → ℝ) (b D X : ℝ) : Prop where
  base : 1 < b
  pos : 0 < D
  gap : D < b
  start : 0 < X
  initial : 0 < φ X
  mono : MonotoneOn φ (Ici X)
  bound : ∀ x ≥ X, φ (b*x) ≤ D * φ x

namespace Upper

variable {φ : ℝ → ℝ} {b D X x h : ℝ} (H : Upper φ b D X)
include H

theorem positive (hx : X ≤ x) : 0 < φ x :=
  H.initial.trans_le (H.mono le_rfl hx hx)

theorem power (hx : X ≤ x) (k : ℕ) : φ (b^k*x) ≤ D^k * φ x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc,pow_succ',mul_assoc]
    exact (H.bound _ (hx.trans (le_mul_of_one_le_left (H.start.trans_le hx).le
      (one_le_pow₀ H.base.le)))).trans (mul_le_mul_of_nonneg_left ih H.pos.le)

/-- Uniform decrease at all larger arguments, not just on one grid. -/
theorem separation {ε : ℝ} (hε : 0 < ε) :
    ∃ A ≥ 1, ∀ x ≥ X, ∀ y ≥ A*x, φ y / y < ε * (φ x / x) := by
  have hb := zero_lt_one.trans H.base
  have hD := H.pos
  have hq := (div_lt_one hb).mpr H.gap
  have hq₀ := div_pos hD hb
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀.le hq).const_mul D
  rw [mul_zero] at ht
  obtain ⟨n,hn⟩ := (ht.eventually_lt_const hε).exists
  have hn₀ := one_le_pow₀ (n := n) H.base.le
  refine ⟨b^n,hn₀,?_⟩
  intro x hx y hy
  have hx₀ := H.start.trans_le hx
  have hφ := H.positive hx
  have hn' := (le_div_iff₀ hx₀).mpr hy
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near (hn₀.trans hn') H.base
  have hnk : n ≤ k := Nat.le_of_lt_succ ((pow_lt_pow_iff_right₀ H.base).mp (hn'.trans_lt hk'))
  have hxy := (le_mul_of_one_le_left hx₀.le hn₀).trans hy
  have hyl := (le_div_iff₀ hx₀).mp hk
  have hyu := ((div_lt_iff₀ hx₀).mp hk').le
  have hy₀ := hx₀.trans_le hxy
  have hφy := (H.mono (hx.trans hxy) ((hx.trans hxy).trans hyu) hyu).trans (H.power hx (k+1))
  have hsmall := (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq₀.le hq.le hnk)
    H.pos.le).trans_lt hn
  calc
    _ ≤ (D^(k+1) * φ x) / (b^k*x) :=
      (div_le_div_of_nonneg_right hφy hy₀.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hyl)
    _ = D * (D/b)^k * (φ x / x) := by rw [div_pow,pow_succ]; field_simp
    _ < _ := mul_lt_mul_of_pos_right hsmall (div_pos hφ hx₀)

/-- A bound on the ratio at x yields a uniform upper cutoff. -/
theorem cutoff {C : ℝ} (hC : 0 < C) :
    ∃ A ≥ 1, ∀ x ≥ X, ∀ h : ℝ, φ x / x ≤ C*h → ∀ y ∈ levelSet φ h, y ≤ A*x := by
  obtain ⟨A,hA,hs⟩ := H.separation (inv_pos.mpr hC)
  refine ⟨A,hA,?_⟩
  intro x hx h h₀ y hy
  by_contra! hlt
  exact hy.2.not_gt ((hs x hx y hlt.le).trans_le ((inv_mul_le_iff₀ hC).mpr h₀))

theorem bounded (hh : 0 < h) : BddAbove (levelSet φ h) := by
  obtain ⟨A,_,ha⟩ := H.cutoff (div_pos (div_pos H.initial H.start) hh)
  exact ⟨A*X, fun _ hy => ha X le_rfl h (by rw [div_mul_cancel₀ _ hh.ne']) _ hy⟩

theorem diverges : Tendsto (inverse φ) (𝓝[>] 0) atTop := by
  apply tendsto_atTop.mpr
  intro u
  let y := max 1 (max X u)
  have hy : 1 ≤ y := le_max_left _ _
  have hx : X ≤ y := (le_max_left _ u).trans (le_max_right _ _)
  have hu : u ≤ y := (le_max_right X u).trans (le_max_right _ _)
  have hp := div_pos (H.positive hx) (zero_lt_one.trans_le hy)
  filter_upwards [Ioo_mem_nhdsGT hp] with h hh
  exact hu.trans (le_csSup (H.bounded hh.1) ⟨hy,hh.2.le⟩)

/-- Any diverging frequency whose clock is comparable to the remaining
time is comparable to the generalized inverse at that time. -/
theorem invert {α : Type*} {l : Filter α} {x h : α → ℝ}
    (hx : Tendsto x l atTop) (hc : Comparable l h (fun t => φ (x t) / x t)) :
    Comparable l x (fun t => inverse φ (h t)) := by
  obtain ⟨c,hc,C,hC,he⟩ := hc
  obtain ⟨A,hA,ha⟩ := H.cutoff (inv_pos.mpr hc)
  obtain ⟨B,hB,hb⟩ := H.separation (inv_pos.mpr hC)
  have hA₀ := zero_lt_one.trans_le hA
  have hB₀ := zero_lt_one.trans_le hB
  refine ⟨A⁻¹,inv_pos.mpr hA₀,B,hB₀,?_⟩
  filter_upwards [he,hx.eventually (eventually_ge_atTop X),
    hx.eventually (eventually_ge_atTop (max 1 X * B))] with t ht h₀ h₁
  have h₂ := (le_div_iff₀ hB₀).mpr h₁
  have h₃ := hb _ ((le_max_right 1 X).trans h₂) (x t) (by rw [mul_div_cancel₀ _ hB₀.ne'])
  have hz : x t / B ∈ levelSet φ (h t) :=
    ⟨(le_max_left 1 X).trans h₂,ht.2.trans ((lt_inv_mul_iff₀ hC).mp h₃).le⟩
  have hpos := (mul_pos hc (div_pos (H.positive h₀) (H.start.trans_le h₀))).trans_le ht.1
  constructor
  · exact (inv_mul_le_iff₀ hA₀).mpr
      (csSup_le ⟨_,hz⟩ (ha _ h₀ _ ((le_inv_mul_iff₀ hc).mpr ht.1)))
  · rw [mul_comm B]
    exact (div_le_iff₀ hB₀).mp (le_csSup (H.bounded hpos) hz)

/-- Even a discontinuous weight takes values of the right order at the
supremum. The endpoint itself need not belong to the superlevel set. -/
theorem crossing :
    ∀ᶠ h in 𝓝[>] (0:ℝ), h/2 ≤ φ (inverse φ h) / inverse φ h ∧
      φ (inverse φ h) / inverse φ h ≤ 2*h := by
  filter_upwards [H.diverges.eventually (eventually_ge_atTop (2*X)),
    H.diverges.eventually (eventually_ge_atTop 1),self_mem_nhdsWithin] with h hx h₁ hh
  let y := inverse φ h
  have hy : 0 < y := zero_lt_one.trans_le h₁
  have hx' : X ≤ y/2 := by change 2*X ≤ y at hx; linarith
  have hbd := H.bounded hh
  have hy' : y/2 < y := by linarith
  have hne : (levelSet φ h).Nonempty := by
    by_contra! he
    unfold y inverse at hy
    rw [he,Real.sSup_empty] at hy
    exact hy.false
  obtain ⟨z,hz,hz'⟩ := exists_lt_of_lt_csSup hne (show y/2 < sSup (levelSet φ h) from hy')
  have hzy : z ≤ y := le_csSup hbd hz
  have hxz := hx'.trans hz'.le
  have hxy := hxz.trans hzy
  have h₂ : φ (2*y) / (2*y) < h := by
    by_contra! he
    exact (show y < 2*y by linarith).not_ge
      (le_csSup hbd (show 2*y ∈ levelSet φ h from ⟨by linarith,he⟩))
  have hh₀ : 0 < h := hh
  constructor
  · apply (le_div_iff₀ hy).mpr
    calc
      _ = h*(y/2) := by ring
      _ ≤ h*z := mul_le_mul_of_nonneg_left hz'.le hh₀.le
      _ ≤ φ z := (le_div_iff₀ (H.start.trans_le hxz)).mp hz.2
      _ ≤ _ := H.mono hxz hxy hzy
  · apply (div_le_iff₀ hy).mpr
    have hyy : y ≤ 2*y := by linarith
    exact ((H.mono hxy (hxy.trans hyy) hyy).trans
      ((div_lt_iff₀ (by positivity : 0 < 2*y)).mp h₂).le).trans_eq (by ring)

end Upper

#print axioms Upper.diverges
#print axioms Upper.invert
#print axioms Upper.crossing

end Kirchhoff.Sharp.Dilation
