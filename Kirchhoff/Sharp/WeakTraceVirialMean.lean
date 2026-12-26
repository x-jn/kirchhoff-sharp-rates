module

public import Kirchhoff.Sharp.WeakTraceVirial
public import Kirchhoff.Sharp.WeakTraceMean
public import Kirchhoff.Sharp.NecessaryVirial

@[expose] public section

/-!
# A sharper mean bound from the terminal virial identity

On the entire final interval the comparison center can be fixed at
the upper endpoint of the asymptotic stiffness range. The signed
virial integral absorbs the affine part of the majorant.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter MeasureTheory Necessary Virial
open scoped Topology

variable {T γ b r B : ℝ} {p q : ℕ → ℝ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

private theorem departure_of_envelope {X : Flow} {t s a Δ L K H : ℝ}
    (h : X.Valid T) (ht : t ∈ Ico 0 T) (hs : s ∈ Ico t T)
    (he : ∀ r ∈ Icc t s, K*(|X.c r-L|/√L) ≤ H+residual a Δ (X.c r)) :
    K * centerDeparture X L t s ≤
      (s-t)*H + |∫ v in t..s, residual a Δ (X.c v)| := by
  have hc := (stiffness_continuous h).mono
    (show Icc t s ⊆ Ico 0 T from fun _ hv => ⟨ht.1.trans hv.1,hv.2.trans_lt hs.2⟩)
  have hi : IntervalIntegrable (fun r => K*(|X.c r-L|/√L)) volume t s :=
    (continuousOn_const.mul ((hc.sub continuousOn_const).abs.div_const _)).intervalIntegrable_of_Icc
      hs.1
  have hg : IntervalIntegrable (fun r => residual a Δ (X.c r)) volume t s :=
    ((show Continuous (residual a Δ) by unfold Virial.residual; fun_prop).comp_continuousOn hc)
      |>.intervalIntegrable_of_Icc hs.1
  have hb : IntervalIntegrable (fun _ => H) volume t s := intervalIntegrable_const
  have hm := intervalIntegral.integral_mono_on hs.1 hi (hb.add hg) he
  simp only [intervalIntegral.integral_add hb hg,
    intervalIntegral.integral_const,smul_eq_mul] at hm
  rw [centerDeparture,← intervalIntegral.integral_const_mul]
  exact hm.trans (add_le_add le_rfl (le_abs_self _))

/-- The virial comparison holds at the same prescribed center for
every interval and every strict excess over the mean coefficient. -/
theorem TracePair.virial_departure (h : TracePair T u p q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) :
    let X := Flow.physical T u
    let a := terminalStiffness p
    let m := escapedMass p q (doubledEnergy u 0)
    ∀ ν > virialSlope a m, ∀ᶠ d in 𝓝[>] (0:ℝ),
      ∀ s ∈ Ioo (T-d) T, centerDeparture X (a+m) (T-d) s ≤ ν*d := by
  intro X a m
  let K := (2*a+3*m/2)*√(a+m)
  have ha : 0 < a := zero_lt_one.trans_le (terminalStiffness_ge p)
  have hm : 0 ≤ m := escapedMass_nonneg h.bound
  have hK : 0 < K := by unfold K; positivity
  have he : K*virialSlope a m = m*(a+m) := by
    calc
      K*virialSlope a m = m*(√(a+m))^2 := by unfold K virialSlope; field_simp
      _ = m*(a+m) := by rw [sq_sqrt (by positivity)]
  intro ν hν
  let ε := (K*ν-m*(a+m))/2
  have hε : 0 < ε := half_pos (sub_pos.mpr (he.symm.trans_lt (mul_lt_mul_of_pos_left hν hK)))
  obtain ⟨b,hb,hc⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (h.virial_envelope hu hT hε)
  filter_upwards [h.virial_uniform hu hT ε hε,Ioo_mem_nhdsGT hT,
    Ioo_mem_nhdsGT (sub_pos.mpr hb)] with d hvir hd hd'
  intro s hs
  have ht : T-d ∈ Ico 0 T := ⟨(sub_pos.mpr hd.2).le,sub_lt_self _ hd.1⟩
  have hb' : b < T-d := by linarith only [hd'.2]
  have hh := departure_of_envelope (X := X) (a := a) (Δ := energyDefect u p q)
    (L := a+m) (K := K) (H := m*(a+m)+ε)
    (valid hu hT) ht (show s ∈ Ico (T-d) T from ⟨hs.1.le,hs.2⟩)
    (fun _ hr => hc ⟨hb'.trans_le hr.1,hr.2.trans_lt hs.2⟩)
  apply (mul_le_mul_iff_right₀ hK).mp
  refine hh.trans ?_
  have hb'' := mul_le_mul_of_nonneg_right (show s-(T-d) ≤ d by linarith only [hs.2])
    (show 0 ≤ m*(a+m)+ε by positivity)
  refine (add_le_add hb'' (hvir s ⟨hs.1.le,hs.2.le⟩).le).trans_eq ?_
  unfold ε
  ring

theorem TracePair.virial_mean_rate (h : TracePair T u p q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) :
    MeanStiffnessRate T u
      (virialSlope (terminalStiffness p) (escapedMass p q (doubledEnergy u 0))) := by
  have ha : 0 < terminalStiffness p := zero_lt_one.trans_le (terminalStiffness_ge p)
  have hm := escapedMass_nonneg h.bound
  refine ⟨by unfold virialSlope; positivity,?_⟩
  intro ν hν
  exact (h.virial_departure hu hT ν hν).mono fun _ hd => ⟨_,h.virial_center hu hT,hd⟩

/-- Either frequent upper estimate forces a strict improvement of
the earlier constraint on the full terminal radius. -/
theorem terminal_virial_inequality {f g : ℝ → ℝ}
    (h : TracePair T u (fun n => freq n * coeff f n) (coeff g))
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (hb : unbounded T u)
    (hγ : 0 < γ) (hγ' : γ < 1) (hr : 0 < r) (hw : Data (weight γ b) r f g)
    (hB : 0 < B) (hupper :
      (∃ᶠ d in 𝓝[>] (0:ℝ), M u (T-d) ≤ B * rate γ b d) ∨
      (∃ᶠ d in 𝓝[>] (0:ℝ), I T u d ≤
        (B^2 / ((1+γ)/(1-γ))) * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) d)) :
    let a := terminalStiffness (fun n => freq n * coeff f n)
    let m := escapedMass (fun n => freq n * coeff f n) (coeff g) (doubledEnergy u 0)
    let ρ := radius (weight γ b) f g
    let K := 2*ρ*(B/√m)^(γ-1)*(1/(1-γ):ℝ)^b
    0 < K ∧ K ≤ virialSlope a m ∧ virialSlope a m < m/(2*√(a+m/2)) := by
  intro a m ρ K
  have hv := terminal_mean_oscillation h hu hT hb hγ hγ' hr hw hB hupper
  have hg := h.defect_of_critical hu hT hb ((terminalData_iff.mpr hw).critical_power_log hγ hr)
  have hm : 0 < m := escapedMass_pos hg
  have ha : 0 < a := zero_lt_one.trans_le (terminalStiffness_ge _)
  exact ⟨hv.1,(h.virial_mean_rate hu hT).lower_of_frequent hv.2,virialSlope_lt ha hm⟩

end Kirchhoff.Sharp

#print axioms Kirchhoff.Sharp.TracePair.virial_departure
#print axioms Kirchhoff.Sharp.TracePair.virial_mean_rate
#print axioms Kirchhoff.Sharp.terminal_virial_inequality
