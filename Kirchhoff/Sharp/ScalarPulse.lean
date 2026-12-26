module

public import Kirchhoff.Sharp.ScalarPulseGain
public import Kirchhoff.Sharp.FarCount
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-!
# Exact criterion for the scalar model

A generation of index g has scaled length 2π J² aˡ w_g. For an arbitrary
piecewise constant stiffness with the stated bounds, exact mean one and
bounded variation per generation, the quadratic test is both sufficient
and necessary for uniform subexponential transfer outside a fixed band.

The lower construction is for this larger scalar class. It is independent
of the Kirchhoff matching equations.
-/

noncomputable section
namespace Kirchhoff.Sharp.ScalarPulse

open Gevrey Gevrey.Averaging Real Finset Filter

/-- The first generation of the run is j. -/
def durations (L : Shift) (a : ℝ) (J l j i : ℕ) : ℝ :=
  length ((J:ℝ)^2 * a^l * L.w (j+i))

/-- Two-sided control for squared lengths, allowing both endpoints
to lie strictly inside their respective generations. -/
def Uniform (L : Shift) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ᶠ J : ℕ in atTop, ∀ l j : ℕ, l+K < j →
    ∀ (n : ℕ) (z : ℕ → State), Run (durations L a J l j) z n →
      Distortion (ε * ((J:ℝ)^2 * a^l * L.w l)) (sqSize (z 0)) (sqSize (z n))

variable {L : Shift} {a ε : ℝ}

/-- The sufficient bound in fact holds without discarding any band. -/
theorem upper (ha : 1 < a) (h : L.Square a) (hε : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, ∀ (l j n : ℕ) (z : ℕ → State), Run (durations L a J l j) z n →
      Distortion (ε * ((J:ℝ)^2 * a^l * L.w l)) (sqSize (z 0)) (sqSize (z n)) := by
  have ht : Tendsto (fun J : ℕ => ε/2 * (J:ℝ)^2) atTop atTop :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (half_pos hε)
  have h₀ := div_pos (half_pos hε) factor_pos
  filter_upwards [ht.eventually (eventually_ge_atTop 80),
    tendsto_natCast_atTop_atTop.eventually (h.cap 1 zero_le_one h₀)] with J hJ hcap l j n z hz
  let q := fun i => (J:ℝ)^2 * a^l * L.w (j+i)
  have hsum : (∑ i ∈ range n, min 1 ((q i)^2)) ≤ ε/2 / factor * ((J:ℝ)^2 * a^l * L.w l) := by
    have hinj : Set.InjOn (fun i => j+i) (range n : Set ℕ) :=
      fun _ _ _ _ he => Nat.add_left_cancel he
    have hh := hcap l ((range n).image fun i => j+i)
    rw [sum_image hinj] at hh
    simpa only [one_mul] using hh
  have hfixed : 80 ≤ ε/2 * ((J:ℝ)^2 * a^l * L.w l) := by
    rw [mul_assoc _ (a^l)]
    apply hJ.trans
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (sq_nonneg _)
      ((one_le_pow₀ h.growth.le).trans (Shift.geometric_floor ha h.growth l))) (half_pos hε).le
  apply (Run.bound (q := q) hz).mono (sqSize_nonneg _) (sqSize_nonneg _)
  apply (add_le_add (mul_le_mul_of_nonneg_left hsum factor_pos.le) hfixed).trans_eq
  rw [← mul_assoc factor, mul_div_cancel₀ _ factor_pos.ne']
  ring

private theorem lower {l K J : ℕ} {s : Finset ℕ} (ha : 1 < a) (hε : 0 < ε)
    (hf : ∀ j ∈ s, l+K < j) (hh : ∀ j ∈ s, 1 ≤ (J:ℝ)^2 * a^l * L.w j)
    (hc : ε * ((J:ℝ)^2 * a^l * L.w l) < (s.card:ℝ)) :
    ∃ (n : ℕ) (z : ℕ → State), Run (durations L a J l (l+K+1)) z n ∧ sqSize (z 0) = 1 ∧
      exp (ε * log 8 * ((J:ℝ)^2 * a^l * L.w l)) < sqSize (z n) := by
  have ha₀ := zero_lt_one.trans ha
  have hw := L.positive l
  have hpos : 0 < (s.card:ℝ) := lt_of_le_of_lt (by positivity) hc
  have hs : s.Nonempty := card_pos.mp (by exact_mod_cast hpos)
  let m := s.max' hs
  let n := m-(l+K)
  have hm : m ∈ s := s.max'_mem hs
  have hsub : s ⊆ Ioc (l+K) m :=
    fun i hi => mem_Ioc.mpr ⟨hf i hi,s.le_max' i hi⟩
  have hn : s.card ≤ n := (card_le_card hsub).trans_eq (Nat.card_Ioc _ _)
  let q := fun i => (J:ℝ)^2 * a^l * L.w (l+K+1+i)
  have hq (i : ℕ) (hi : i < n) : 1 ≤ q i := by
    apply (hh m hm).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact L.decreasing (by unfold n at hi; omega)
  obtain ⟨z,hz,h₀,hgain⟩ := growing_run hq
  refine ⟨n,z,hz,h₀,?_⟩
  have hlog := Real.log_pos (by norm_num : (1:ℝ) < 8)
  apply lt_of_lt_of_le _ hgain
  rw [← Real.exp_log (by positivity : 0 < (8:ℝ)^n),Real.log_pow,Real.exp_lt_exp]
  rw [mul_right_comm ε]
  exact mul_lt_mul_of_pos_right (hc.trans_le (Nat.cast_le.mpr hn)) hlog

/-- When the test fails, every fixed width incurs exponential growth
at every sufficiently large integer scale on some consecutive run. -/
theorem failure (ha : 1 < a) (hg : 1 < a * L.d) (h : ¬L.Square a) :
    ∃ δ > (0:ℝ), ∀ K : ℕ, ∀ᶠ J : ℕ in atTop, ∃ (l n : ℕ) (z : ℕ → State),
      Run (durations L a J l (l+K+1)) z n ∧ sqSize (z 0) = 1 ∧
      exp (δ * ((J:ℝ)^2 * a^l * L.w l)) < sqSize (z n) := by
  have hc : ¬L.FarCount a := fun hu => h ((Shift.square_iff_farCount ha hg).mpr hu)
  unfold Shift.FarCount at hc
  push Not at hc
  obtain ⟨ε,hε,hc⟩ := hc
  refine ⟨ε * log 8,mul_pos hε (Real.log_pos (by norm_num)),?_⟩
  intro K
  obtain ⟨J₀,h₀⟩ := hc K
  filter_upwards [eventually_ge_atTop J₀] with J hJ
  obtain ⟨l,s,hf,hh,hcard⟩ := h₀ J hJ
  exact ⟨l,lower ha hε hf hh hcard⟩

theorem uniform_iff_square (ha : 1 < a) (hg : 1 < a * L.d) :
    Uniform L a ↔ L.Square a := by
  constructor
  · intro hu
    by_contra h
    obtain ⟨δ,hδ,hf⟩ := failure ha hg h
    obtain ⟨K,hK⟩ := hu δ hδ
    obtain ⟨J,hJ,l,n,z,hz,h₀,hbad⟩ := (hK.and (hf K)).exists
    have hbound := (hJ l _ (Nat.lt_succ_self _) n z hz).forward
    rw [h₀,mul_one] at hbound
    exact hbad.not_ge hbound
  · intro h ε hε
    refine ⟨0,?_⟩
    filter_upwards [upper ha h hε] with J hJ l j _
    exact hJ l j

theorem uniform_iff_logTail {φ : ℝ → ℝ} (h : Window a L φ) (ha : 1 < a)
    (hg : 1 < a * L.d) : Uniform L a ↔ LogTail φ :=
  (uniform_iff_square ha hg).trans (h.square_iff_logTail ha hg)

end Kirchhoff.Sharp.ScalarPulse

#print axioms Kirchhoff.Sharp.ScalarPulse.upper
#print axioms Kirchhoff.Sharp.ScalarPulse.failure
#print axioms Kirchhoff.Sharp.ScalarPulse.uniform_iff_square
#print axioms Kirchhoff.Sharp.ScalarPulse.uniform_iff_logTail
