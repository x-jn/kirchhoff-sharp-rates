module

public import Kirchhoff.Sharp.NecessaryCutoff
public import Kirchhoff.Sharp.NecessaryLevels

@[expose] public section

/-!
# Continuous necessary clock with the sharp universal coefficient

The cost function G is only a monotone minorant of the costs on
integer modes. No upper estimate, inverse function or continuity of
G is needed. The slack in the strict spectral coefficient absorbs
the additive error in the real cutoff bound.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter MeasureTheory Necessary
open scoped Topology

variable {X : Flow} {T d x₀ z z' E t N : ℝ} {φ G : ℝ → ℝ}

private theorem enlarge_cutoff (hE : 0 < E) (hz : 0 < z) (hz' : z < z') (B : ℝ) :
    ∀ᶠ x : ℝ in atTop, E * x^2 + B ≤ z'/z * E * x^2 := by
  have h₁ := (one_lt_div hz).mpr hz'
  have h₂ := sub_pos.mpr (lt_mul_of_one_lt_left hE h₁)
  filter_upwards [eventually_ge_atTop (B / (z'/z * E - E)), eventually_ge_atTop 1]
    with x hx hx₁
  have hh := hx.trans (le_self_pow₀ hx₁ (by decide : (2:ℕ) ≠ 0))
  linarith only [(div_le_iff₀ h₂).mp hh]

private theorem restore_energy {L D h : ℝ} (hz : 0 < z) (hz' : z < z') (hd : 0 ≤ D)
    (hb : 2 * z' * L ≤ z'/z * E * h + D) : 2 * z * L ≤ E * h + D := by
  have h₁ := (one_lt_div hz).mpr hz'
  apply (mul_le_mul_iff_of_pos_left (zero_lt_one.trans h₁)).mp
  rw [mul_add, ← mul_assoc (z'/z) E, ← mul_assoc (z'/z) (2*z), mul_left_comm (z'/z) 2,
    div_mul_cancel₀ z' hz.ne']
  exact hb.trans (add_le_add_right (le_mul_of_one_le_left hd h₁.le) _)

/-- Uniform control of the mass along every passage from a late
observation to a higher integral level. -/
theorem uniform_cutoff (h : X.Valid T) (hu : X.Unbounded T) (hs : TailData X φ d)
    (hG : ∀ᶠ N in atTop, ∀ n, N ≤ freq n → G N ≤ freq n * φ (freq n))
    (hz : 0 < z) (hz' : z < z') (hd : z' < 2*d) :
    ∃ b > 0, b ≤ T ∧ ∀ᶠ N in atTop, ∀ y ∈ Ioo 0 b, ∀ x ≥ N, ∀ v ∈ Ico (T-y) T,
      X.F v ≤ z' * G x → X.M2 v ≤ z'/z * X.E * x^2 := by
  obtain ⟨B,a,ha,hcut⟩ := cutoff_cost h hu hs (hz.trans hz') hd hG
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (hcut.and (enlarge_cutoff (h.E_pos hu) hz hz' B))
  refine ⟨min a T,lt_min ha h.positive,min_le_right ..,?_⟩
  filter_upwards [eventually_ge_atTop N₀] with N h₀ y hy x hx v hv hF
  have hv' : T-v ∈ Ioo 0 a :=
    ⟨sub_pos.mpr hv.2, by linarith only [hv.1,hy.2,show min a T ≤ a from min_le_left ..]⟩
  obtain ⟨hc,hc'⟩ := hN₀ x (h₀.trans hx)
  specialize hc _ hv'
  rw [sub_sub_cancel] at hc
  exact (hc hF).trans hc'

/-- A necessary continuous clock for arbitrary spectral costs. The
integral exists in the usual sense, independently of the condition on
the time of observation. -/
theorem continuous_cost_tail (h : X.Valid T) (hu : X.Unbounded T) (hs : TailData X φ d)
    (hg : Tendsto G atTop atTop) (hm : MonotoneOn G (Ici x₀))
    (hG : ∀ᶠ N in atTop, ∀ n, N ≤ freq n → G N ≤ freq n * φ (freq n))
    (hz : 0 < z) (hz' : z < 2*d) :
    ∃ a > 0, ∀ᶠ N in atTop, IntegrableOn (fun v => G v / v^3) (Ioi N) ∧
      ∀ y ∈ Ioo 0 a, X.F (T-y) ≤ z * G N →
        2*z * (∫ v in Ioi N, G v / v^3) ≤ X.E*y + X.F (T-y)/N^2 := by
  obtain ⟨z',hz₁,hz₂⟩ := exists_between hz'
  have hz₀ := hz.trans hz₁
  obtain ⟨b,hb,hbT,hcut⟩ := uniform_cutoff h hu hs hG hz hz₁ hz₂
  have he := h.E_pos hu
  have hlevel := (hg.const_mul_atTop hz).eventually (eventually_ge_atTop (X.F (T-b/2)))
  refine ⟨b,hb,?_⟩
  filter_upwards [eventually_ge_atTop x₀, hcut, eventually_gt_atTop 0,
    hg.eventually (eventually_ge_atTop 0), hlevel] with N hx hC hN hp hL
  have aux (y : ℝ) (hy : y ∈ Ioo 0 b) (hl : X.F (T-y) ≤ z * G N) :
      IntegrableOn (fun v => G v / v^3) (Ioi N) ∧
      2*z * (∫ v in Ioi N, G v / v^3) ≤ X.E*y + X.F (T-y)/N^2 := by
    have ht : T-y ∈ Ico 0 T := ⟨sub_nonneg.mpr (hy.2.le.trans hbT),
      sub_lt_self T hy.1⟩
    have hd := hl.trans (mul_le_mul_of_nonneg_right hz₁.le hp)
    obtain ⟨hi,hbound⟩ := ClockIntegral.bound h hu ht (by positivity : 0 < z'/z * X.E)
      hz₀ hN hp (hm.mono (Ici_subset_Ici.mpr hx)) hd (fun x hx' _ => hC y hy x hx')
    rw [sub_sub_cancel] at hbound
    exact ⟨hi, restore_energy hz hz₁ (div_nonneg (h.F_nonneg ht) (sq_nonneg _)) hbound⟩
  exact ⟨(aux (b/2) ⟨half_pos hb,half_lt_self hb⟩ hL).1,
    fun y hy hl => (aux y hy hl).2⟩

#print axioms continuous_cost_tail

end Kirchhoff.Sharp
