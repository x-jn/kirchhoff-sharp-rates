module

public import Kirchhoff.Sharp.FarPowers
public import Kirchhoff.Sharp.PeriodicNaturalGrid

@[expose] public section

/-!
# Counting heavy generations in the far future alone

The obstruction from the heavy count persists if the band width may
depend on the tolerance, the waiting scale is integral, and only an
unbounded set of good waiting scales is requested. The lower count
growth absorbs the omitted prefix. Monotonicity lets a shift in the
tested generation compensate for a change in the waiting scale.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Shift

open Finset Filter

variable {L : Shift} {a : ℝ}

/-- After choosing a width one can find arbitrarily large integer scales
with few heavy generations strictly beyond that width, for every label. -/
def FarCount (L : Shift) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ J₀ : ℕ, ∃ J ≥ J₀, ∀ l : ℕ, ∀ s : Finset ℕ,
    (∀ j ∈ s, l+K < j) → (∀ j ∈ s, 1 ≤ (J:ℝ)^2 * a^l * L.w j) →
    (s.card : ℝ) ≤ ε * ((J:ℝ)^2 * a^l * L.w l)

theorem HeavyCount.farCount (h : L.HeavyCount a) : L.FarCount a := by
  intro ε hε
  refine ⟨0, ?_⟩
  intro J₀
  have ht : Tendsto (fun J : ℕ => (J:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  obtain ⟨J,hJ,hc⟩ := ((eventually_ge_atTop J₀).and (ht.eventually (h.count hε))).exists
  exact ⟨J,hJ,fun l s _ => hc l s⟩

private theorem omitted_bound (ha : 1 < a) (hg : 1 < a * L.d) (K l : ℕ) :
    (↑(l+K+1) : ℝ) ≤ ((K:ℝ)+1 + (a*L.d-1)⁻¹) * (a^l * L.w l) := by
  have hc := sub_pos.mpr hg
  have hm := geometric_floor ha hg l
  have hb := one_add_mul_sub_le_pow (show -1 ≤ a*L.d by linarith) l
  have hl : (l:ℝ) ≤ (a*L.d-1)⁻¹ * (a^l * L.w l) := by
    rw [← div_eq_inv_mul, le_div_iff₀ hc]
    linarith only [hb,hm]
  have hk := le_mul_of_one_le_right (by positivity : 0 ≤ (K:ℝ)+1)
    ((one_le_pow₀ hg.le).trans hm)
  rw [add_mul, Nat.cast_add, Nat.cast_add, Nat.cast_one]
  linarith only [hl,hk]

private theorem full_at_one_scale (h : L.FarCount a) (ha : 1 < a) (hg : 1 < a * L.d)
    {ε : ℝ} (he : 0 < ε) :
    ∃ Y : ℝ, 0 < Y ∧ ∀ l : ℕ, ∀ s : Finset ℕ, (∀ j ∈ s, 1 ≤ Y * a^l * L.w j) →
      (s.card : ℝ) ≤ ε * (Y * a^l * L.w l) := by
  obtain ⟨K,hK⟩ := h (ε/2) (half_pos he)
  have ht : Tendsto (fun J : ℕ => ε/2 * (J:ℝ)^2) atTop atTop :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (half_pos he)
  obtain ⟨J₀,h₀⟩ := eventually_atTop.mp ((eventually_gt_atTop (0:ℕ)).and
    (ht.eventually (eventually_ge_atTop ((K:ℝ)+1 + (a*L.d-1)⁻¹))))
  obtain ⟨J,hJ,hc⟩ := hK J₀
  obtain ⟨hj,hh⟩ := h₀ J hJ
  have ha₀ := zero_lt_one.trans ha
  refine ⟨(J:ℝ)^2,by positivity,?_⟩
  intro l s hs
  have hw := L.positive l
  let t := s.filter (fun j => l+K < j)
  let u := s.filter (fun j => ¬l+K < j)
  have ht₁ := hc l t (fun _ hj => (mem_filter.mp hj).2)
    (fun _ hj => hs _ (mem_filter.mp hj).1)
  have ht₂ : (u.card : ℝ) ≤ ε/2 * ((J:ℝ)^2 * a^l * L.w l) := by
    have hu : u ⊆ range (l+K+1) := by
      intro j h'
      exact mem_range.mpr (Nat.lt_succ_of_le (le_of_not_gt (mem_filter.mp h').2))
    apply (Nat.cast_le.mpr ((card_le_card hu).trans_eq (card_range _))).trans
    apply (omitted_bound ha hg K l).trans
    apply (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ a^l * L.w l)).trans_eq
    ring
  have hs' : (t.card:ℝ) + (u.card:ℝ) = (s.card:ℝ) := by
    rw [← Nat.cast_add]
    exact congrArg Nat.cast (card_filter_add_card_filter_not (fun j => l+K < j))
  linarith only [ht₁,ht₂,hs']

theorem FarCount.heavyCount (h : L.FarCount a) (ha : 1 < a) (hg : 1 < a * L.d) :
    L.HeavyCount a := by
  refine ⟨hg, ?_⟩
  intro ε he
  have ha₀ := zero_lt_one.trans ha
  obtain ⟨Y,hY,hc⟩ := full_at_one_scale h ha hg (div_pos he ha₀)
  filter_upwards [eventually_ge_atTop Y] with X hX l s hs
  obtain ⟨m,h₁,h₂⟩ := exists_nat_pow_near ((one_le_div hY).mpr hX) ha
  have hX' := hY.trans_le hX
  have hlo : X * a^l ≤ Y * a^(m+1+l) := by
    have h₃ := (div_lt_iff₀ hY).mp h₂
    rw [mul_comm _ Y] at h₃
    rw [pow_add a (m+1), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₃.le (by positivity)
  have hup : Y * a^(m+1+l) ≤ a * (X * a^l) := by
    have h₃ := (le_div_iff₀ hY).mp h₁
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ a^l)) ha₀.le)
    rw [pow_add a (m+1), pow_succ]
    exact le_of_eq (by ring)
  have hw := L.positive (m+1+l)
  apply (hc (m+1+l) s (fun j hj => (hs j hj).trans
    (mul_le_mul_of_nonneg_right hlo (L.positive j).le))).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul hup (L.decreasing (Nat.le_add_left l (m+1)))
    hw.le (by positivity)) (div_pos he ha₀).le).trans_eq
  rw [mul_assoc a, ← mul_assoc, div_mul_cancel₀ _ ha₀.ne']

theorem square_iff_farCount (ha : 1 < a) (hg : 1 < a * L.d) :
    L.Square a ↔ L.FarCount a :=
  (square_iff_heavyCount ha).trans ⟨fun h => h.farCount, fun h => h.heavyCount ha hg⟩

end Kirchhoff.Gevrey.Shift

namespace Kirchhoff.Sharp

open Gevrey

variable {a r : ℝ} {L : Shift} {φ : ℝ → ℝ}

theorem Window.farCount_iff_logTail (h : Window a L φ) (ha : 1 < a) (hg : 1 < a * L.d) :
    L.FarCount a ↔ LogTail φ :=
  (Shift.square_iff_farCount ha hg).symm.trans (h.square_iff_logTail ha hg)

theorem Window.powerCap_iff_logTail (h : Window a L φ) (ha : 1 < a) (hg : 1 < a * L.d)
    (hr : 1 < r) : L.PowerCap a r ↔ LogTail φ :=
  (Shift.powerCap_iff_square ha hr).trans (h.square_iff_logTail ha hg)

end Kirchhoff.Sharp

#print axioms Kirchhoff.Gevrey.Shift.square_iff_farCount
#print axioms Kirchhoff.Sharp.Window.farCount_iff_logTail
#print axioms Kirchhoff.Sharp.Window.powerCap_iff_logTail
