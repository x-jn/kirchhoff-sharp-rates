module

public import Kirchhoff.Sharp.WeakTraceMass

@[expose] public section

/-!
# Asymptotic interval of the stiffness

The strain and the kinetic energy each have the corresponding terminal
quantity as a lower bound in the limit inferior. Conservation then gives
an upper bound on the limiting stiffness. The width of the resulting
interval equals the mass in the quantitative escape estimate.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary Escape
open scoped Topology

variable {T E ω : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ} {p q : ℕ → ℝ}

def terminalStiffness (p : ℕ → ℝ) := 1 + ∑' n, p n^2

def terminalCenter (p q : ℕ → ℝ) (E : ℝ) :=
  terminalStiffness p + escapedMass p q E / 2

def terminalSlope (p q : ℕ → ℝ) (E : ℝ) :=
  escapedMass p q E / (2 * √(terminalCenter p q E))

theorem terminalStiffness_ge (p : ℕ → ℝ) : 1 ≤ terminalStiffness p :=
  le_add_of_nonneg_right (tsum_nonneg fun _ => sq_nonneg _)

theorem escapedMass_nonneg (he : phaseEnergy 1 p q ≤ E) : 0 ≤ escapedMass p q E := by
  have h := zero_le_one.trans (terminalStiffness_ge p)
  change 0 ≤ √((terminalStiffness p)^2 + 2*(E-phaseEnergy 1 p q)) - terminalStiffness p
  rw [sub_nonneg]
  exact (Real.sqrt_sq h).symm.trans_le (Real.sqrt_le_sqrt
    (le_add_of_nonneg_right (by linarith only [he])))

theorem terminalCenter_ge (he : phaseEnergy 1 p q ≤ E) : 1 ≤ terminalCenter p q E :=
  (terminalStiffness_ge p).trans (le_add_of_nonneg_right (div_nonneg (escapedMass_nonneg he) (by norm_num)))

theorem terminalSlope_nonneg (he : phaseEnergy 1 p q ≤ E) : 0 ≤ terminalSlope p q E :=
  div_nonneg (escapedMass_nonneg he) (by positivity)

theorem mass_mul_center (he : phaseEnergy 1 p q ≤ E) :
    escapedMass p q E * terminalCenter p q E = E - phaseEnergy 1 p q := by
  let a := terminalStiffness p
  let d := E - phaseEnergy 1 p q
  have hd : 0 ≤ d := sub_nonneg.mpr he
  have hs := Real.sq_sqrt (show 0 ≤ a^2 + 2*d by positivity)
  change (√(a^2+2*d)-a)*(a+(√(a^2+2*d)-a)/2) = d
  linarith only [hs]

private theorem square_lower {A : ℝ → ℕ → ℝ} {ε : ℝ}
    (ht : ∀ n, Tendsto (fun t => A t n) (𝓝[<] T) (𝓝 (p n)))
    (hp : Summable (fun n => p n^2))
    (hA : ∀ᶠ t in 𝓝[<] T, Summable (fun n => A t n ^ 2)) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[<] T, (∑' n, p n^2)-ε ≤ ∑' n, A t n^2 := by
  have hs : Tendsto (fun F : Finset ℕ => ∑ n ∈ F, p n^2) atTop (𝓝 (∑' n, p n^2)) := hp.hasSum
  obtain ⟨F,hF⟩ := (hs.eventually_const_lt (sub_lt_self _ hε)).exists
  have hu := tendsto_finsetSum F fun n _ => (ht n).pow 2
  filter_upwards [hA,hu.eventually_const_lt hF] with t hs' hlow
  exact hlow.le.trans (hs'.sum_le_tsum F (fun _ _ => sq_nonneg _))

theorem TracePair.stiffness_window (h : TracePair T u p q) (hu : SmoothSolution u T u₀ u₁)
    (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) :
    let a := terminalStiffness p
    let m := escapedMass p q (doubledEnergy u 0)
    ∀ᶠ t in 𝓝[<] T, a-ε ≤ (Flow.physical T u).c t ∧ (Flow.physical T u).c t ≤ a+m+ε := by
  intro a m
  let X := Flow.physical T u
  have hm : 0 ≤ m := escapedMass_nonneg h.bound
  have ha : 1 ≤ a := terminalStiffness_ge p
  have hmass : m * (a+m/2) = X.E - phaseEnergy 1 p q := mass_mul_center h.bound
  have he : (a+m)^2 = 1 + 2*(X.E - ∑' n, q n^2) := by
    unfold phaseEnergy at hmass
    unfold a terminalStiffness at hmass ⊢
    linarith only [hmass]
  have ht : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T := Ico_mem_nhdsLT hT
  have hp := square_lower (fun n => (h.coord n).1) h.psum
    (ht.mono fun t h₁ => (phase_sums hu t h₁).1) hε
  have hq := square_lower (fun n => (h.coord n).2) h.qsum
    (ht.mono fun t h₁ => (phase_sums hu t h₁).2) hε
  filter_upwards [ht,hp,hq] with t ht' hp' hq'
  rw [(strain_hasSum hu _ ht').tsum_eq] at hp'
  refine ⟨by unfold a terminalStiffness; linarith only [hp'],?_⟩
  have htE := phase_eq hu t ht'
  rw [phaseEnergy,(strain_hasSum hu _ ht').tsum_eq] at htE
  change X.c t ≤ a+m+ε
  have hpos : 0 ≤ a+m+ε := by linarith only [ha,hm,hε]
  apply le_of_sq_le_sq _ hpos
  change (∑' n, coeff (velocity u t) n^2) + 1*(X.c t-1) + (X.c t-1)^2/2 = X.E at htE
  linarith only [he,hq',htE,sq_nonneg ε,mul_le_mul_of_nonneg_right
    (show 1 ≤ a+m by linarith only [ha,hm]) hε.le]

theorem TracePair.centered (h : TracePair T u p q) (hu : SmoothSolution u T u₀ u₁)
    (hT : 0 < T) (hω : terminalSlope p q (doubledEnergy u 0) < ω) :
    let L := terminalCenter p q (doubledEnergy u 0)
    ∀ᶠ t in 𝓝[<] T, |(Flow.physical T u).c t - L| ≤ ω * √L := by
  intro L
  let m := escapedMass p q (doubledEnergy u 0)
  have hL : 0 < L := zero_lt_one.trans_le (terminalCenter_ge h.bound)
  have h₁ : m < ω * (2 * √L) := (div_lt_iff₀ (by positivity : 0 < 2 * √L)).mp hω
  have hε : 0 < ω * √L - m/2 := by linarith only [h₁]
  filter_upwards [h.stiffness_window hu hT hε] with t ht
  rw [abs_le]
  have hid : L = terminalStiffness p + m/2 := rfl
  change terminalStiffness p - (ω*√L-m/2) ≤ (Flow.physical T u).c t ∧
    (Flow.physical T u).c t ≤ terminalStiffness p + m + (ω*√L-m/2) at ht
  constructor <;> linarith only [ht.1,ht.2,hid]

end Kirchhoff.Sharp

#print axioms Kirchhoff.Sharp.mass_mul_center
#print axioms Kirchhoff.Sharp.TracePair.centered
