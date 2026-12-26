module

public import Kirchhoff.Gevrey.ScaleTraceRadius
public import Kirchhoff.Gevrey.ScaleRate

@[expose] public section

/-!
# Two-sided control of the spectral radius including the weak trace

The same lower and upper bounds on the admissible radius apply at
every interior time, at time zero and at the weak terminal trace.
The packet bounds and both spectral estimates are attached to the
timed trajectory before the existential quantifiers are introduced.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Scale

open Real Set Filter
open Cascade.Trial.ArcTable (fixedLower fixedUpper)
open Terminal (packet)
open FixedTerminal (Approximation)
open scoped Topology

variable {φ : ℝ → ℝ} {a : ℝ} {L : Shift} {U V R l u β E : ℝ} {J W : ℕ} {d : ℕ → ℝ}
  {P : Approximation β E} {w : P.Trajectory}

def WithTrace (φ : ℝ → ℝ) (a : ℝ) (L : Shift) (β E : ℝ) : Prop :=
  ∃ (T : ℝ) (u₀ u₁ : ℝ → ℝ) (v : ℝ → ℝ → ℝ)
    (h : SmoothBreakdown T u₀ u₁ v) (f g : ℝ → ℝ),
    FixedTerminal.Profile β E T v f g h.smooth.energy_domains ∧
    (∀ s : ℝ, 0 < s →
      (∀ t ∈ Ico 0 T, Sobolev.ordinarySq (1 + s) (v t) +
        Sobolev.ordinarySq s (velocity v t) ≠ ⊤) ∧
      Tendsto (fun t => Sobolev.pairNorm s (v t) (velocity v t)) (𝓝[<] T) atTop) ∧
    (∃ d i, Sharp.Bands a L.w T v d i) ∧
    (∃ r > 0, Sharp.Data φ r u₀ u₁ ∧
      (∀ t ∈ Ico 0 T, Sharp.Data φ r (v t) (velocity v t)) ∧ Sharp.Data φ r f g) ∧
    (∃ r₀ > 0, ∀ r ≥ r₀, ¬ Sharp.Data φ r u₀ u₁ ∧
      (∀ t ∈ Ico 0 T, ¬ Sharp.Data φ r (v t) (velocity v t)) ∧ ¬ Sharp.Data φ r f g)

theorem Timed.with_trace (ht : Timed w d) (h : TraceLower w (H a L J))
    (hW : Sharp.Window a L φ) (ha : 1 < a) (hL : L.Square a) (hg : 1 < a * L.d)
    (hJ : 1 ≤ J) (hR : 0 < R) (hl : 0 < l) (hu : 0 < u) (hV : 0 < V) (hU : 0 < U)
    (hlo : P.lo = fixedLower (H a L J) a R l)
    (hhi : P.hi = fixedUpper (H a L J) W a R u)
    (hf : ∀ j n, n ∈ packet P.slot j → V * (R * a^j) ≤ freq n ∧ freq n ≤ U * (R * a^j))
    (hφ : ∃ r > 0, Summable (fun n => exp (2*r*φ (freq n)) * P.A n ^ 2)) :
    WithTrace φ a L β E := by
  obtain ⟨r, hr, hφ'⟩ := hφ
  refine ⟨w.endTime, w.wave 0, w.initVelocity, w.wave, w.breakdown, w.profile, w.speed,
    w.terminal_profile, fun _ h => w.ordinary h,
    ⟨_, _, ht.bands ha hL hg hJ hR hl hu hV hU hlo hhi hf⟩,
    ⟨r, hr, phi_data w hφ'⟩, ?_⟩
  apply ht.common_ceiling h hW ha hL hg hJ hR hu (mul_pos hV hR) (mul_pos hU hR) hhi
  intro j n hn
  rw [mul_assoc V, mul_assoc U]
  exact hf j n hn

#print axioms Timed.with_trace

end Kirchhoff.Gevrey.Scale
