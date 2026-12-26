module

public import Kirchhoff.Sharp.NecessarySupportData
public import Kirchhoff.Sharp.NecessaryDefectClock
public import Kirchhoff.Sharp.NecessaryDefectRates

@[expose] public section

/-!
# Recovering a nonzero initial mode from the time remaining

At every sufficiently late observation, a single inequality holds
simultaneously over all positive cutoffs. Each cutoff yields a mode
whose initial amplitude cannot be too small. No external spectral
weight is assumed.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary MeasureTheory
open scoped Topology

variable {G : ℝ → ℝ} {T z B D y N : ℝ} {p q : ℕ → ℝ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

private theorem charge_bound (hm : Monotone G) (hz : 0 < z) (hN : 0 < N)
    (hD : 0 < D) (hy : 0 < y) (hi : IntegrableOn (fun v => G v / v^3) (Ioi N))
    (hb : B ≤ z * G N → 2*z * (∫ v in Ioi N, G v / v^3) ≤ D*y + B/N^2) :
    z*G N ≤ B + D*y*N^2 := by
  rcases le_total (z*G N) B with h|h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨hc,he⟩ := ClockIntegral.inverse_cube hN (G N)
  have hl := setIntegral_mono_on hc hi measurableSet_Ioi (fun x hx =>
    div_le_div_of_nonneg_right (hm (le_of_lt hx)) (pow_nonneg (hN.trans hx).le 3))
  have h₀ : z*G N/N^2 ≤ D*y + B/N^2 := by
    calc
      _ = 2*z * (∫ v in Ioi N, G N / v^3) := by
        rw [mul_comm 2 z,mul_assoc,he,mul_div_assoc]
      _ ≤ _ := (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2*z)).trans (hb h)
  rw [div_le_iff₀ (sq_pos_of_pos hN),add_mul,div_mul_cancel₀ _ (by positivity)] at h₀
  exact h₀.trans_eq (add_comm ..)

/-- For any strict upper bound on the missing energy and any multiplier
below two, every cutoff detects a high mode of controlled initial cost. -/
theorem DefectBudget.recover_mode (hD : DefectBudget (Flow.physical T u) T D)
    (hpos : 0 < D) (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hb : unbounded T u) (hz : 0 < z) (hz' : z < 2) :
    ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ N > 0, ∃ n, N ≤ freq n ∧ 0 < inputEnergy u₀ u₁ n ∧
      z * (freq n * max 1 (-log (inputEnergy u₀ u₁ n))) < I T u y + D*y*N^2 := by
  let X := Flow.physical T u
  let a := inputEnergy u₀ u₁
  obtain ⟨w,hw,hw'⟩ := exists_between hz'
  have hw₀ := hz.trans hw
  obtain ⟨r,hr,hr'⟩ := exists_between (show w / 4 < 1 / 2 by linarith only [hw'])
  have hd := support_data hu hT (by linarith only [hr,hw₀] : 0 < r)
    (by linarith only [hr'])
  have hs : UnboundedSupport a := input_support hu hT hb
  obtain ⟨b,hb₀,hc⟩ := hD.continuous_cost hpos hu hT hd hb hs.tendsto
    (hs.mono.monotoneOn (Ici 0)) hs.comparison hw₀ (by linarith only [hr])
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp hc
  have hf := cumulative_diverges (valid hu hT) hb
  have hI : Tendsto (I T u) (𝓝[>] (0:ℝ)) atTop :=
    tendsto_atTop.mpr fun b => Flow.remaining_eventually (T := T)
      (P := fun _ t => b ≤ X.F t) (tendsto_atTop.mp hf b)
  filter_upwards [Ioo_mem_nhdsGT hb₀,
    hI.eventually (eventually_ge_atTop (w * supportCost a N₀))] with y hy hi N hN
  have hbound : w * supportCost a N ≤ I T u y + D*y*N^2 := by
    rcases le_total N N₀ with h|h
    · have hy₀ := hy.1
      exact ((mul_le_mul_of_nonneg_left (hs.mono h) hw₀.le).trans hi).trans
        (le_add_of_nonneg_right (by positivity))
    · exact charge_bound hs.mono hw₀ hN hpos hy.1 (hN₀ N h).1 ((hN₀ N h).2 y hy)
  have hlt := (mul_lt_mul_of_pos_right hw (hN.trans_le (hs.le_cost N))).trans_le hbound
  obtain ⟨n,hn,hp,hn'⟩ := hs.exists_lt ((lt_div_iff₀' hz).mpr hlt)
  exact ⟨n,hn,hp,(lt_div_iff₀' hz).mp hn'⟩

/-- A form needing only the solution and its initial data. -/
theorem recover_mode (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hb : unbounded T u) (hz : 0 < z) (hz' : z < 2) :
    ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ N > 0, ∃ n, N ≤ freq n ∧ 0 < inputEnergy u₀ u₁ n ∧
      z * (freq n * max 1 (-log (inputEnergy u₀ u₁ n))) <
        I T u y + doubledEnergy u 0*y*N^2 := by
  obtain ⟨p,q,h⟩ := trace_pair hu hT
  have he := (valid hu hT).E_pos hb
  have hd := h.budget hu hT (sub_lt_self _ ((h.positive_iff hu hT).mpr he))
  exact hd.recover_mode he hu hT hb hz hz'

#print axioms DefectBudget.recover_mode
#print axioms recover_mode

end Kirchhoff.Sharp
