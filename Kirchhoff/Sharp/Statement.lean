module

public import Kirchhoff.Numerals
public import Kirchhoff.Sharp.PowerBands
public import Kirchhoff.Sharp.Threshold
public import Kirchhoff.PDE.Sobolev

@[expose] public section

/-!
# Simultaneous conclusions in the physical variables

A single choice of T, the initial state, the wave and the limiting state
precedes all the moment, order and radius quantifiers. Energy-coordinate
limits determine weak convergence since the conserved energy bounds the
orbit. The proof also gives convergence in the weak topology of the
Dirichlet energy space.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Set Filter Necessary
open Gevrey.Scale (WeightedData)
open scoped Topology ContDiff

/-- A predicate holds at the initial pair, at every smooth time, and at
the separately specified terminal pair. -/
def Throughout (P : (ℝ → ℝ) → (ℝ → ℝ) → Prop)
    (T : ℝ) (u₀ u₁ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (f g : ℝ → ℝ) : Prop :=
  P u₀ u₁ ∧ (∀ t ∈ Ico 0 T, P (u t) (velocity u t)) ∧ P f g

/-- Common conclusions including the smooth weak trace and its energy deficit.
The real supremum in Threshold is accompanied by two actual tests of summability. -/
structure Outcome (φ : ℝ → ℝ) (T : ℝ) (u₀ u₁ : ℝ → ℝ) (u : ℝ → ℝ → ℝ)
    (f g : ℝ → ℝ) : Prop where
  breakdown : SmoothBreakdown T u₀ u₁ u
  energy : ∀ t ∈ Ico 0 T, doubledEnergy u t = 2002000
  smooth : ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g
  boundary : f 0 = 0 ∧ f Real.pi = 0 ∧ g 0 = 0 ∧ g Real.pi = 0
  domains : ∀ b : ℝ, InDomain b f ∧ InDomain b g
  limits : ∀ n : ℕ,
    Tendsto (fun t => freq n * coeff (u t) n) (𝓝[<] T) (𝓝 (freq n * coeff f n)) ∧
    Tendsto (fun t => coeff (velocity u t) n) (𝓝[<] T) (𝓝 (coeff g n))
  defect : ∀ t ∈ Ico 0 T, 1001000 ≤ doubledEnergy u t -
    ((∫ y in Ioo 0 Real.pi, g y ^ 2) + strain f + strain f ^ 2 / 2)
  noStrong : ∀ r : ℕ → ℝ, Tendsto r atTop (𝓝[<] T) → ∀ a b : ℕ → ℝ,
    Summable (fun n => a n ^ 2 + b n ^ 2) →
      ¬ Tendsto (fun k => ∑' n, energyDiff u (r k) a b n) atTop (𝓝 0)
  ordinary : ∀ s : ℝ, 0 < s →
    (∀ t ∈ Ico 0 T, Sobolev.ordinarySq (1 + s) (u t) +
      Sobolev.ordinarySq s (velocity u t) ≠ ⊤) ∧
    Tendsto (fun t => Sobolev.pairNorm s (u t) (velocity u t)) (𝓝[<] T) atTop
  thresholds : ∃ r R : ℝ, 0 < r ∧ r < R ∧ Throughout (Threshold φ r R) T u₀ u₁ u f g
  radii : ∀ t ∈ Ico 0 T, ∀ ψ : ℝ → ℝ, Sharp.radii ψ (u t) (velocity u t) = Sharp.radii ψ u₀ u₁
  weighted : ∀ t ∈ Ico 0 T, ∀ W : ℕ → ℝ, (∀ n, 0 ≤ W n) →
    (WeightedData W (u t) (velocity u t) ↔ WeightedData W u₀ u₁)

section
attribute [local instance] Kirchhoff.numeralFour

/-- The Gevrey specialization, with no logarithmic or power loss. -/
def GevreyRates (s T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ σ : ℝ, 0 < σ → Comparable (𝓝[<] T) (Z σ u)
    (fun t => (T-t) ^ (-(4*σ*s)/(s-1)))) ∧
  Comparable (𝓝[<] T) (M u) (fun t => (T-t) ^ (-s/(s-1))) ∧
  Comparable (𝓝[>] (0:ℝ)) (I T u) (fun h => h ^ (-(s+1)/(s-1)))

end

/-- Scalar hypotheses only. The frequency ratio is fixed before the profile. -/
def Realization : Prop :=
  ∃ a : ℝ, 1 < a ∧ a < 18/5 ∧ ∀ L : Gevrey.Shift, L.Good a →
    ∀ φ : ℝ → ℝ, Window a L φ →
    ∃ T u₀ u₁ u f g d i, Outcome φ T u₀ u₁ u f g ∧ Bands a L.w T u d i

def PowerLogFamily : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 1 → ∀ b : ℝ, ∃ T u₀ u₁ u f g,
    Outcome (weight γ b) T u₀ u₁ u f g ∧
    Throughout (OrderThreshold γ b) T u₀ u₁ u f g ∧ Rates γ b T u

def GevreyFamily : Prop :=
  ∀ s : ℝ, 1 < s → ∃ T u₀ u₁ u f g,
    Outcome (fun x : ℝ => x ^ (1/s:ℝ)) T u₀ u₁ u f g ∧
    Throughout (GevreyThreshold s) T u₀ u₁ u f g ∧
    (∃ r > 0, Throughout (GevreyData s r) T u₀ u₁ u f g) ∧ GevreyRates s T u

end Kirchhoff.Sharp
