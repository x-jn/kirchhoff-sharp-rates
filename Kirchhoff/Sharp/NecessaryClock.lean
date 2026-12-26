module

public import Kirchhoff.Sharp.Data
public import Kirchhoff.Sharp.NecessaryPassage

@[expose] public section

/-!
# A necessary spectral clock for the physical Kirchhoff string

Only eventual positivity and monotonicity of the weight are assumed.
The conclusion includes actual convergence of the clock evaluated on
every geometric grid. No inverse, differentiability, regular variation
or doubling property is needed.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter MeasureTheory Necessary
open scoped Topology

variable {X : Flow} {T t N r a x₀ : ℝ} {φ : ℝ → ℝ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

theorem Data.iff_modal (hu : SmoothSolution u T u₀ u₁) :
    Data φ r u₀ u₁ ↔ ModalData (Flow.physical T u) φ r := by
  have hq (n : ℕ) : coeff (u 0) n = coeff u₀ n :=
    setIntegral_congr_fun measurableSet_Ioo fun x hx =>
      congrArg (fun z => z * sine n x) (hu.initial x (Ioo_subset_Icc_self hx)).1
  have hp (n : ℕ) : coeff (velocity u 0) n = coeff u₁ n :=
    setIntegral_congr_fun measurableSet_Ioo fun x hx =>
      congrArg (fun z => z * sine n x) (hu.initial x (Ioo_subset_Icc_self hx)).2
  simp only [ModalData, Data, Flow.e, Flow.physical, hq, hp, add_comm (coeff u₁ _ ^ 2)]

theorem Data.modal (hw : Data φ r u₀ u₁) (hu : SmoothSolution u T u₀ u₁) :
    ModalData (Flow.physical T u) φ r := (Data.iff_modal hu).mp hw

theorem clock_cutoff (h : X.Valid T) (hr : 0 < r) (hw : TailData X φ r)
    (hp : 0 < φ x₀) (hm : MonotoneOn φ (Ici x₀)) :
    ∀ᶠ N in atTop, ∀ v ∈ Ico 0 T, |X.b 0| + X.F v ≤ r * N * φ N →
      X.M2 v ≤ (X.E+1)*N^2 := by
  obtain ⟨A, _, hs⟩ := real_split h hw
  filter_upwards [eventually_ge_atTop x₀, eventually_ge_atTop A,
    eventually_ge_atTop 1] with N hN hA h₁
  intro v hv hq
  have hh (n : ℕ) (hn : N ≤ freq n) :
      |X.b 0| + X.F v ≤ r * freq n * φ (freq n) := by
    have hp' := hp.le.trans (hm le_rfl hN hN)
    exact hq.trans (mul_le_mul (mul_le_mul_of_nonneg_left hn hr.le)
      (hm hN (hN.trans hn) hn) hp' (mul_nonneg hr.le (freq_pos n).le))
  have h₂ := hs _ _ _ hv hh (fun n => h.coarse_bound n hv)
  have hhA := hA.trans (le_self_pow₀ h₁ (by decide : (2:ℕ) ≠ 0))
  linarith only [h₂, hhA]

/-- An unbounded physical solution forces the discrete quasianalytic
integral to converge. Its tail gives a lower bound on the time remaining
whenever the cumulative second moment is below the indicated level. -/
theorem geometric_clock (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hr : 0 < r) (hw : Data φ r u₀ u₁) (hb : unbounded T u)
    (hp : 0 < φ x₀) (hm : MonotoneOn φ (Ici x₀)) (ha : 1 < a) :
    Tendsto (I T u) (𝓝[>] (0:ℝ)) atTop ∧
    ∀ᶠ N in atTop, Summable (fun j : ℕ => φ (a^j*N)/(a^j*N)) ∧
      ∀ h ∈ Ioc 0 T, I T u h ≤ r/(2*a) * N * φ N →
        (1-1/a)*r/(doubledEnergy u 0+1) * (∑' j : ℕ, φ (a^j*N)/(a^j*N)) ≤ h := by
  let X := Flow.physical T u
  have hv : X.Valid T := valid hu hT
  have hf := cumulative_diverges hv hb
  refine ⟨tendsto_atTop.mpr (fun z => Flow.remaining_eventually (T := T)
      (P := fun _ t => z ≤ X.F t) (tendsto_atTop.mp hf z)), ?_⟩
  have ht : TailData X φ r := (hw.modal hu).half (fourth_moment hu hv.zero)
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (clock_cutoff hv hr ht hp hm)
  have ha₀ := zero_lt_one.trans ha
  have hd : 0 < r/(2*a) * φ x₀ := by positivity
  filter_upwards [eventually_ge_atTop x₀, eventually_ge_atTop N₀, eventually_gt_atTop 0,
    eventually_ge_atTop (|X.b 0| / (r/(2*a) * φ x₀))] with N hN h₀ hN' hB
  have hp' := hp.trans_le (hm le_rfl hN hN)
  have hl : |X.b 0| ≤ r/(2*a) * N * φ N := by
    apply ((div_le_iff₀ hd).mp hB).trans
    rw [mul_left_comm, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hm le_rfl hN hN) (by positivity)
  have hh (t : ℝ) (ht : X.F t ≤ r/(2*a) * N * φ N) :
      |X.b 0| + X.F t ≤ r/a * N * φ N := by
    exact (add_le_add hl ht).trans_eq (by field_simp; ring)
  have aux {t : ℝ} := tail_passage (t := t) hv hb hr ha hN' hp' (hm.mono (Ici_subset_Ici.mpr hN))
    (fun x hx => hN₀ x (h₀.trans hx))
  have hz : X.F 0 ≤ r/(2*a) * N * φ N := hv.F_zero.le.trans (by positivity)
  refine ⟨(aux hv.zero (hh 0 hz)).1, fun h hh' hi => ?_⟩
  have hv' : T-h ∈ Ico 0 T := ⟨sub_nonneg.mpr hh'.2, sub_lt_self T hh'.1⟩
  have hc := (aux hv' (hh _ hi)).2
  rw [sub_sub_cancel] at hc
  exact hc

#print axioms Data.modal
#print axioms clock_cutoff
#print axioms geometric_clock

end Kirchhoff.Sharp
