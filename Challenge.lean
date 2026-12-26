module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Group.LIntegral

/-!
# Optimal blow-up rates and spectral regularity for the classical Kirchhoff string

Jianuo Xu. Read power_log_string and gevrey_string together with necessary_rates.
The unknown is a real function on a fixed string with no external force.
The weight uses the square root of the eigenvalue. One choice of data, wave,
lifespan and terminal pair works for every positive moment. Weak convergence
is expressed by all the energy coordinates, on a bounded orbit.

The Dirichlet conventions are adapted from Jianuo Xu, kirchhoff-gevrey,
ce2beb3e420baa4b9fc26f1520cacfe27ef0c743, CC BY 4.0.
-/

@[expose] public section

/-- A named proof for the ordinary numeral two. This keeps the implicit
proof in real and extended-real literals identical across module boundaries. -/
theorem Kirchhoff.numeralTwo : Nat.AtLeastTwo 2 := inferInstance

/-- Named evidence for the coefficient in powers of the spectral frequency. -/
theorem Kirchhoff.numeralFour : Nat.AtLeastTwo 4 := inferInstance

noncomputable section

namespace Kirchhoff

open Set Filter MeasureTheory
open scoped Topology ContDiff

/-- A zero-based index enumerates the positive integer frequencies. -/
def freq (n : ℕ) : ℝ := (n : ℝ) + 1

/-- Normalized Dirichlet eigenfunction with eigenvalue `freq n ^ 2`. -/
def sine (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2 / Real.pi) * Real.sin (freq n * x)

/-- Real sine coefficient with respect to Lebesgue measure. -/
def coeff (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ x in Ioo 0 Real.pi, f x * sine n x

/-- Coefficient of the spectral power `A^s f`. -/
def mode (s : ℝ) (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  freq n ^ (2 * s) * coeff f n

/-- Power domain for the positive Dirichlet Laplacian. -/
def InDomain (s : ℝ) (f : ℝ → ℝ) : Prop :=
  MemLp f 2 (volume.restrict (Ioo 0 Real.pi)) ∧
    Summable (fun n => mode s f n ^ 2)

/-- Squared norm of `A^s f`, used together with `InDomain s f`. -/
def normSq (s : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑' n, mode s f n ^ 2

/-- Differentiation in time is from the right at the initial time. -/
def velocity (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  derivWithin (fun r => u r x) (Ici 0) t

/-- Second time derivative. -/
def acceleration (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  velocity (velocity u) t x

/-- Positive Laplacian in the interior. The solution imposes zero endpoint values. -/
def laplacian (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (deriv f) x

/-- Squared norm of the spatial derivative. -/
def strain (f : ℝ → ℝ) : ℝ :=
  ∫ x in Ioo 0 Real.pi, deriv f x ^ 2

/-- The conserved quantity uses the same spatial derivative as the equation. -/
def doubledEnergy (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ x in Ioo 0 Real.pi, velocity u t x ^ 2) + strain (u t) + strain (u t) ^ 2 / 2

/-- Smoothness includes the initial time and both endpoints. The derivative and
integrability conditions make the meaning of every term of the equation explicit. -/
structure SmoothSolution (u : ℝ → ℝ → ℝ) (T : ℝ) (u₀ u₁ : ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ (Function.uncurry u) (Ico 0 T ×ˢ Icc 0 Real.pi)
  initial : ∀ x ∈ Icc 0 Real.pi, u 0 x = u₀ x ∧ velocity u 0 x = u₁ x
  boundary : ∀ t ∈ Ico 0 T, u t 0 = 0 ∧ u t Real.pi = 0
  time : ∀ t ∈ Ico 0 T, ∀ x ∈ Icc 0 Real.pi,
    HasDerivWithinAt (fun r => u r x) (velocity u t x) (Ici 0) t ∧
    HasDerivWithinAt (fun r => velocity u r x) (acceleration u t x) (Ici 0) t
  space : ∀ t ∈ Ico 0 T, ∀ x ∈ Ioo 0 Real.pi,
    HasDerivAt (u t) (deriv (u t) x) x ∧
    HasDerivAt (deriv (u t)) (deriv (deriv (u t)) x) x
  integrable : ∀ t ∈ Ico 0 T,
    IntegrableOn (fun x => deriv (u t) x ^ 2) (Ioo 0 Real.pi) ∧
    IntegrableOn (fun x => velocity u t x ^ 2) (Ioo 0 Real.pi)
  equation : ∀ t ∈ Ico 0 T, ∀ x ∈ Ioo 0 Real.pi,
    acceleration u t x + (1 + strain (u t)) * laplacian (u t) x = 0

/-- Contribution to squared energy-space distance from the pair `(a,b)`.
Here `a` represents coefficients of the half-power of the limiting displacement. -/
def energyDiff (u : ℝ → ℝ → ℝ) (t : ℝ) (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  (freq n * coeff (u t) n - a n) ^ 2 + (coeff (velocity u t) n - b n) ^ 2

/-- No strong left limit in the product of the half-power domain and real L². -/
def NoStrongTrace (u : ℝ → ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ a b : ℕ → ℝ, Summable (fun n => a n ^ 2 + b n ^ 2) →
    (∀ t ∈ Ico 0 T, Summable (energyDiff u t a b)) ∧
    ¬ Tendsto (fun t => ∑' n, energyDiff u t a b n) (𝓝[<] T) (𝓝 0)

section
attribute [local instance] Kirchhoff.numeralTwo

/-- Summability at Gevrey order s and radius r, weighted by the modal energy. -/
def GevreyData (s r : ℝ) (u₀ u₁ : ℝ → ℝ) : Prop :=
  Summable (fun n => Real.exp (2*r*freq n ^ (1/s:ℝ)) *
    ((freq n)^2 * (coeff u₀ n)^2 + (coeff u₁ n)^2))

end

/-- A unique maximal smooth wave with conserved energy and full higher-norm divergence. -/
structure SmoothBreakdown (T : ℝ) (u₀ u₁ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  positive : 0 < T
  data : ∀ k : ℕ, InDomain k u₀ ∧ InDomain k u₁
  smooth : SmoothSolution u T u₀ u₁
  domains : ∀ t ∈ Ico 0 T, ∀ b : ℝ, InDomain b (u t) ∧ InDomain b (velocity u t)
  conserved : ∀ t ∈ Ico 0 T, doubledEnergy u t = doubledEnergy u 0
  noTrace : NoStrongTrace u T
  diverges : ∀ σ : ℝ, 0 < σ →
    Tendsto (fun t => normSq (1/2 + σ) (u t) + normSq σ (velocity u t)) (𝓝[<] T) atTop
  unique : ∀ (S : ℝ) (v : ℝ → ℝ → ℝ), SmoothSolution v S u₀ u₁ →
    ∀ t ∈ Ico 0 T, t ∈ Ico 0 S → ∀ y ∈ Icc 0 Real.pi,
      u t y = v t y ∧ velocity u t y = velocity v t y
  maximal : IsGreatest {S | 0 < S ∧ ∃ v, SmoothSolution v S u₀ u₁} T

namespace Gevrey.Scale

/-- Weighted sine energy for a prescribed weight on the modes. -/
def WeightedData (W : ℕ → ℝ) (f g : ℝ → ℝ) : Prop :=
  Summable (fun n => W n * (freq n ^ 2 * coeff f n ^ 2 + coeff g n ^ 2))

end Gevrey.Scale

namespace Sobolev
attribute [local instance] Kirchhoff.numeralTwo
open Real
open scoped ENNReal

/-- Squared fractional seminorm intrinsic to the open interval. -/
def gagliardoSq (s : ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Ioo 0 π, ∫⁻ y in Ioo 0 π,
    ENNReal.ofReal ((f x - f y) ^ 2 / |x - y| ^ (1 + 2 * s))

/-- Squared derivative and Slobodeckij norm at order s. -/
def ordinarySq (s : ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  (∑ k ∈ Finset.range (⌊s⌋₊ + 1),
    ∫⁻ x in Ioo 0 π, ENNReal.ofReal ((iteratedDeriv k f x) ^ 2)) +
  if s = ⌊s⌋₊ then 0 else gagliardoSq (s - ⌊s⌋₊) (iteratedDeriv ⌊s⌋₊ f)

/-- Product norm at orders 1+s and s whenever both terms are finite. -/
def pairNorm (s : ℝ) (f g : ℝ → ℝ) : ℝ :=
  √((ordinarySq (1 + s) f + ordinarySq s g).toReal)

end Sobolev

namespace Necessary
open Real

section
attribute [local instance] Kirchhoff.numeralTwo

/-- Squared norm at one additional derivative. -/
def massSq (u : ℝ → ℝ → ℝ) (t : ℝ) :=
  normSq (1/2) (velocity u t) + normSq 1 (u t)

/-- Norm at one additional derivative. -/
def M (u : ℝ → ℝ → ℝ) (t : ℝ) := √(massSq u t)

/-- Integral of the squared norm up to time T-h. -/
def I (T : ℝ) (u : ℝ → ℝ → ℝ) (h : ℝ) := ∫ v in (0:ℝ)..(T-h), massSq u v

/-- Unboundedness on the half-open lifespan. -/
def unbounded (T : ℝ) (u : ℝ → ℝ → ℝ) :=
  ∀ A : ℝ, ∃ t ∈ Ico 0 T, A < M u t

/-- Power for the upper limit of the rescaled norm. -/
def power (s : ℝ) := s / (s - 1)

/-- Power for the lower limit of the rescaled integral. -/
def exponent (s : ℝ) := 2 * power s - 1

/-- Lower bound for the rescaled integral in terms of doubled energy E. -/
def threshold (E s r : ℝ) :=
  (exponent s / E) ^ exponent s * (4*r) ^ (exponent s + 1)

end

variable {T s p r : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

/-- The two quantitative necessary bounds at Gevrey order s. -/
theorem growth (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hs : 1 < s) (hr : 0 < r) (hw : GevreyData s r u₀ u₁) (hm : unbounded T u) :
    let B := threshold (doubledEnergy u 0) s r
    0 < B ∧
    (∀ b : ℝ, b < B → ∀ᶠ h in 𝓝[>] (0:ℝ), b ≤ h ^ exponent s * I T u h) ∧
    (∀ b : ℝ, b < √(exponent s * B) →
      ∃ᶠ h in 𝓝[>] (0:ℝ), b < h ^ power s * M u (T-h)) := by sorry

/-- The rescaled norm has positive upper limit. -/
theorem positive_limsup (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hs : 1 < s) (hr : 0 < r) (hw : GevreyData s r u₀ u₁) (hm : unbounded T u) :
    ∃ b : ℝ, 0 < b ∧ ∃ᶠ h in 𝓝[>] (0:ℝ), b < h ^ (s / (s-1)) * M u (T-h) := by sorry

end Necessary

namespace Sharp
open Real Necessary
open Gevrey.Scale (WeightedData)

/-- Two-sided comparison with fixed positive constants eventually on the filter. -/
def Comparable {α : Type*} (l : Filter α) (f g : α → ℝ) : Prop :=
  ∃ m > 0, ∃ M > 0, ∀ᶠ x in l, m * g x ≤ f x ∧ f x ≤ M * g x

/-- A power of the frequency with a real power of its logarithm. -/
def weight (γ b x : ℝ) := x ^ γ * (log (exp 1 + x)) ^ b

/-- The frequency scale at remaining time h near zero from above. -/
def rate (γ b h : ℝ) := h ^ (-1 / (1 - γ)) * (log (1 / h)) ^ (b / (1 - γ))

/-- The p-th power of the rate, written with both exponents explicit. -/
def ratePow (γ b p h : ℝ) :=
  h ^ (-p / (1 - γ)) * (log (1 / h)) ^ (p * b / (1 - γ))

/-- The integrated comparison scale with independent exponents. -/
def profileTime (p q h : ℝ) : ℝ := h ^ (-p) * (log (1/h)) ^ q

section
attribute [local instance] Kirchhoff.numeralTwo

/-- The squared pair norm with frequency weight n to the power 4σ. -/
def Z (σ : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :=
  normSq (1/2 + σ) (u t) + normSq σ (velocity u t)

end

section
attribute [local instance] Kirchhoff.numeralTwo

/-- True convergence of the weighted modal energy series at radius r. -/
def Data (φ : ℝ → ℝ) (r : ℝ) (f g : ℝ → ℝ) : Prop :=
  Summable (fun n => Real.exp (2 * r * φ (freq n)) *
    (freq n ^ 2 * coeff f n ^ 2 + coeff g n ^ 2))

end

section
attribute [local instance] Kirchhoff.numeralTwo

/-- The value of this series, used with an assertion of convergence. -/
def weightedEnergy (φ : ℝ → ℝ) (r : ℝ) (f g : ℝ → ℝ) : ℝ :=
  ∑' n : ℕ, exp (2*r*φ (freq n)) * (freq n ^ 2 * coeff f n ^ 2 + coeff g n ^ 2)

end

/-- Admissible nonnegative radii, including a critical radius exactly when summable. -/
def radii (φ : ℝ → ℝ) (f g : ℝ → ℝ) : Set ℝ :=
  {r : ℝ | 0 ≤ r ∧ Data φ r f g}

/-- The real supremum. For an empty or unbounded set this is zero in Lean. -/
def radius (φ : ℝ → ℝ) (f g : ℝ → ℝ) := sSup (radii φ f g)

/-- A summable radius r and an upper cutoff R, together bounding the true supremum. -/
def Threshold (φ : ℝ → ℝ) (r R : ℝ) (f g : ℝ → ℝ) : Prop :=
  Data φ r f g ∧ (∀ t ≥ R, ¬ Data φ t f g) ∧
  r ≤ radius φ f g ∧ radius φ f g ≤ R

/-- All strictly weaker and all strictly stronger pairs in lexicographic order. -/
def OrderThreshold (γ b : ℝ) (f g : ℝ → ℝ) : Prop :=
  (∀ δ d : ℝ, δ < γ ∨ δ = γ ∧ d < b →
    ∀ t : ℝ, 0 < t → Data (weight δ d) t f g) ∧
  (∀ δ d : ℝ, γ < δ ∨ γ = δ ∧ b < d →
    ∀ t : ℝ, 0 < t → ¬ Data (weight δ d) t f g)

/-- The two open ranges of Gevrey orders at a critical order s. -/
def GevreyThreshold (s : ℝ) (f g : ℝ → ℝ) : Prop :=
  (∀ s' : ℝ, s < s' → ∀ t : ℝ, 0 < t → GevreyData s' t f g) ∧
  (∀ s' : ℝ, 0 < s' → s' < s → ∀ t : ℝ, 0 < t → ¬ GevreyData s' t f g)

/-- A test at the initial state, every interior state, and the terminal pair. -/
def Throughout (P : (ℝ → ℝ) → (ℝ → ℝ) → Prop)
    (T : ℝ) (u₀ u₁ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (f g : ℝ → ℝ) : Prop :=
  P u₀ u₁ ∧ (∀ t ∈ Ico 0 T, P (u t) (velocity u t)) ∧ P f g

/-- Conclusions for a single string. The separate limits are the weak energy trace.
The last two fields concern only smooth times. The deficit uses doubled energy. -/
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
attribute [local instance] Kirchhoff.numeralTwo Kirchhoff.numeralFour

/-- Rates of the whole family of moments, the norm, and the integrated squared norm. -/
def Rates (γ b T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ σ : ℝ, 0 < σ → Comparable (𝓝[<] T) (Z σ u) (fun t => ratePow γ b (4*σ) (T-t))) ∧
  Comparable (𝓝[<] T) (M u) (fun t => rate γ b (T-t)) ∧
  Comparable (𝓝[>] (0:ℝ)) (I T u)
    (fun h => h ^ (-(1+γ)/(1-γ)) * (log (1/h)) ^ (2*b/(1-γ)))

end

section
attribute [local instance] Kirchhoff.numeralFour

/-- The power laws at real Gevrey order s. -/
def GevreyRates (s T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ σ : ℝ, 0 < σ → Comparable (𝓝[<] T) (Z σ u)
    (fun t => (T-t) ^ (-(4*σ*s)/(s-1)))) ∧
  Comparable (𝓝[<] T) (M u) (fun t => (T-t) ^ (-s/(s-1))) ∧
  Comparable (𝓝[>] (0:ℝ)) (I T u) (fun h => h ^ (-(s+1)/(s-1)))

end

/-- Attainment for all real logarithmic corrections and all positive moments. -/
theorem power_log_string (γ b : ℝ) (hγ : 0 < γ) (hγ' : γ < 1) :
    ∃ T u₀ u₁ u f g,
      Outcome (weight γ b) T u₀ u₁ u f g ∧
      Throughout (OrderThreshold γ b) T u₀ u₁ u f g ∧ Rates γ b T u := by sorry

/-- Simultaneous attainment for each Gevrey order strictly above one. -/
theorem gevrey_string (s : ℝ) (hs : 1 < s) :
    ∃ T u₀ u₁ u f g,
      Outcome (fun x : ℝ => x ^ (1/s:ℝ)) T u₀ u₁ u f g ∧
      Throughout (GevreyThreshold s) T u₀ u₁ u f g ∧
      (∃ r > 0, Throughout (GevreyData s r) T u₀ u₁ u f g) ∧ GevreyRates s T u := by sorry

section
attribute [local instance] Kirchhoff.numeralFour

/-- A universal lower coefficient at doubled energy E and radius r. -/
def radiusThreshold (E γ b r : ℝ) :=
  let k := (1+γ)/(1-γ)
  let P := 1/(1-γ)
  (k/E)^k * (4*r*P^b)^(k+1)

end

section
variable {T γ b r : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

/-- Every smooth wave with unbounded norm. The integral estimate is eventual,
whereas each strict lower bound on the normalized norm occurs arbitrarily late. -/
theorem necessary_rates (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hγ : 0 < γ) (hγ' : γ < 1) (hr : 0 < r) (hw : Data (weight γ b) r u₀ u₁)
    (hb : unbounded T u) :
    let k := (1+γ)/(1-γ)
    let B := radiusThreshold (doubledEnergy u 0) γ b r
    0 < B ∧
    (∀ c : ℝ, c < B → ∀ᶠ h in 𝓝[>] (0:ℝ), c * profileTime k (2*b/(1-γ)) h ≤ I T u h) ∧
    (∀ c : ℝ, c < √(k*B) → ∃ᶠ h in 𝓝[>] (0:ℝ), c * rate γ b h < M u (T-h)) := by sorry

/-- The same bounds at the finite positive supremum of admissible radii. -/
theorem necessary_exact_radius (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hγ : 0 < γ) (hγ' : γ < 1) (hR : 0 < radius (weight γ b) u₀ u₁)
    (hb : unbounded T u) :
    let k := (1+γ)/(1-γ)
    let B := radiusThreshold (doubledEnergy u 0) γ b (radius (weight γ b) u₀ u₁)
    0 < B ∧
    (∀ c : ℝ, c < B → ∀ᶠ h in 𝓝[>] (0:ℝ), c * profileTime k (2*b/(1-γ)) h ≤ I T u h) ∧
    (∀ c : ℝ, c < √(k*B) → ∃ᶠ h in 𝓝[>] (0:ℝ), c * rate γ b h < M u (T-h)) := by sorry

end

/-- Growth at each positive admitted radius under the two-sided norm estimate. -/
theorem weighted_log_rate {T γ b r : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (hγ : 0 < γ) (hγ' : γ < 1)
    (hr : 0 < r) (hw : Data (weight γ b) r u₀ u₁)
    (hM : Comparable (𝓝[>] (0:ℝ)) (fun h => M u (T-h)) (rate γ b)) :
    (∀ t ∈ Ico 0 T, Data (weight γ b) r (u t) (velocity u t)) ∧
    Comparable (𝓝[>] (0:ℝ)) (fun h =>
      log (weightedEnergy (weight γ b) r (u (T-h)) (velocity u (T-h))))
      (fun h => h * rate γ b h) ∧
    Tendsto (fun h => weightedEnergy (weight γ b) r (u (T-h)) (velocity u (T-h)))
      (𝓝[>] (0:ℝ)) atTop := by sorry

end Sharp

namespace Escape

section
attribute [local instance] Kirchhoff.numeralTwo

/-- Doubled energy in the frequency times displacement and velocity coordinates. -/
def phaseEnergy (β : ℝ) (p q : ℕ → ℝ) : ℝ :=
  (∑' n, q n ^ 2) + β * (∑' n, p n ^ 2) + (∑' n, p n ^ 2) ^ 2 / 2

end

end Escape

namespace Sharp
open Escape Real Necessary

/-- Terminal coefficient limits with finite energy and the energy inequality. -/
structure TracePair (T : ℝ) (u : ℝ → ℝ → ℝ) (p q : ℕ → ℝ) : Prop where
  coord : ∀ n, Tendsto (fun t => freq n * coeff (u t) n) (𝓝[<] T) (𝓝 (p n)) ∧
    Tendsto (fun t => coeff (velocity u t) n) (𝓝[<] T) (𝓝 (q n))
  psum : Summable (fun n => p n ^ 2)
  qsum : Summable (fun n => q n ^ 2)
  bound : phaseEnergy 1 p q ≤ doubledEnergy u 0

/-- Physical energy lost in the weak limit, in the doubled convention. -/
def energyDefect (u : ℝ → ℝ → ℝ) (p q : ℕ → ℝ) : ℝ :=
  doubledEnergy u 0 - Escape.phaseEnergy 1 p q

section
variable {T γ b r C : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

/-- A finite-time weak energy trace exists even without a spectral assumption. -/
theorem trace_pair (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) :
    ∃ p q, TracePair T u p q := by sorry

/-- A finite normalized integral along one sequence forces escape of energy. -/
theorem critical_integral_escape (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hγ : 0 < γ) (hγ' : γ < 1) (hr : 0 < r) (hw : Data (weight γ b) r u₀ u₁)
    (hb : unbounded T u)
    (hi : ∃ᶠ y in 𝓝[>] (0:ℝ), I T u y ≤ C * profileTime ((1+γ)/(1-γ)) (2*b/(1-γ)) y) :
    0 < radius (weight γ b) u₀ u₁ ∧ NoStrongTrace u T ∧
    (∀ σ : ℝ, 0 < σ →
      Tendsto (fun t => normSq (1 / 2 + σ) (u t) + normSq σ (velocity u t)) (𝓝[<] T) atTop) ∧
    ∃ p q, TracePair T u p q ∧ 0 < energyDefect u p q ∧
      energyDefect u p q < doubledEnergy u 0 ∧
      radiusThreshold (energyDefect u p q) γ b (radius (weight γ b) u₀ u₁) ≤ C := by sorry

end

section
attribute [local instance] Kirchhoff.numeralTwo

/-- The integral of the monotone spectral cost increments against inverse square. -/
def costTail (G : ℝ → ℝ) (x : ℝ) :=
  2 * (∫ v in Ioi x, G v / v^3) - G x / x^2

end

section
variable {T r z x₀ : ℝ} {φ G : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

/-- Necessary inequality for an arbitrary weight and a monotone lower cost. -/
theorem positive_clock (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hw : Data φ r u₀ u₁) (hb : unbounded T u) (hm : MonotoneOn G (Ici x₀))
    (hG : ∀ᶠ N in atTop, ∀ n, N ≤ freq n → G N ≤ freq n * φ (freq n))
    (hz : 0 < z) (hz' : z < 4*r) :
    ∀ᶠ y in 𝓝[>] (0:ℝ),
      IntegrableOn (fun v => max (z*G v - I T u y) 0 / v^3) (Ioi x₀) ∧
      2 * (∫ v in Ioi x₀, max (z*G v - I T u y) 0 / v^3) ≤ doubledEnergy u 0*y := by sorry

end

section
variable {x₀ T r c A : ℝ} {G φ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

/-- The instantaneous norm attains the necessary spectral scale arbitrarily late. -/
theorem costTail_peaks (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hw : Data φ r u₀ u₁) (hb : unbounded T u)
    (hg : Tendsto G atTop atTop) (hm : MonotoneOn G (Ici x₀))
    (hG : ∀ᶠ N in atTop, ∀ n, N ≤ freq n → G N ≤ freq n * φ (freq n))
    (hc : 0 < c) (hE : c * doubledEnergy u 0 < 4*r)
    (hA : 0 < A) (hA' : c * A^2 < 4*r) (L : ℝ) :
    ∃ᶠ h in 𝓝[>] (0:ℝ), h < T ∧ L < M u (T-h)/A ∧
      IntegrableOn (fun v => G v / v^3) (Ioi (M u (T-h)/A)) ∧
      0 < costTail G (M u (T-h)/A) ∧ c * costTail G (M u (T-h)/A) < h := by sorry

end

end Sharp

namespace Duration

/-- The physical start of a generation, adding all previous lengths. -/
def start (d : ℕ → ℝ) (j : ℕ) : ℝ := ∑ k ∈ Finset.range j, d k

end Duration

namespace Gevrey

/-- A normalized positive summable sequence of durations with a lower ratio. -/
structure Shift where
  w : ℕ → ℝ
  d : ℝ
  initial : w 0 = 1
  positive : ∀ j, 0 < w j
  decreasing : Antitone w
  step : ∀ j, w j * d ≤ w (j+1)
  sums : Summable w

namespace Shift

/-- The uniform squared phase test, including strict growth of the waiting counts. -/
structure Square (L : Shift) (a : ℝ) : Prop where
  growth : 1 < a * L.d
  cap : ∀ Z : ℝ, 0 ≤ Z → ∀ {δ : ℝ}, 0 < δ →
    ∀ᶠ J : ℝ in atTop, ∀ l : ℕ, ∀ s : Finset ℕ,
      (∑ j ∈ s, min 1 ((Z * J^2 * a^l * L.w j)^2)) ≤ δ * (J^2 * a^l * L.w l)

end Shift

end Gevrey

namespace Sharp
open Gevrey Duration Real Necessary

/-- Weight comparison on every fixed multiplicative frequency interval. -/
def Window (a : ℝ) (L : Shift) (φ : ℝ → ℝ) : Prop :=
  ∀ V > 0, ∀ U > 0, ∃ c > 0, ∃ C > 0, ∀ (j : ℕ) (x : ℝ),
    V * a^j ≤ x → x ≤ U * a^j →
    c * (a^j * L.w j) ≤ φ x ∧ φ x ≤ C * (a^j * L.w j)

/-- The sum of all remaining durations beginning at j. -/
def tail (w : ℕ → ℝ) (j : ℕ) := ∑' k : ℕ, w (j+k)

/-- One ordered partition of physical time and all the moment comparisons. -/
structure Bands (a : ℝ) (w : ℕ → ℝ) (T : ℝ) (u : ℝ → ℝ → ℝ)
    (d : ℕ → ℝ) (i : ℝ → ℕ) : Prop where
  positive : ∀ j, 0 < d j
  total : HasSum d T
  lengths : ∃ c > 0, ∃ C > 0, ∀ j, c * w j ≤ d j ∧ d j ≤ C * w j
  covers : ∀ t ∈ Ico 0 T, t ∈ Ico (start d (i t)) (start d (i t + 1))
  limit : Tendsto i (𝓝[<] T) atTop
  clock : ∃ c > 0, ∃ C > 0, ∀ j t, t ∈ Icc (start d j) (start d (j+1)) →
    c * tail w j ≤ T-t ∧ T-t ≤ C * tail w j
  moments : ∀ σ : ℝ, 0 < σ → ∃ c > 0, ∃ C > 0, ∀ t ∈ Ico 0 T,
    c * (a ^ i t) ^ (4 * σ) ≤ Z σ u t ∧ Z σ u t ≤ C * (a ^ i t) ^ (4 * σ)

/-- The weight divided by frequency on a geometric sequence starting at R. -/
def grid (a R : ℝ) (φ : ℝ → ℝ) (j : ℕ) := φ (R * a^j) / (R * a^j)

/-- The spectral tail integral, used with integrability on the interval. -/
def continuousTail (φ : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in Ioi x, φ y / y^2

/-- Comparison for all sampling factors, and also for the integral if monotone. -/
def Correspondence (a : ℝ) (φ : ℝ → ℝ) (T : ℝ) (u : ℝ → ℝ → ℝ)
    (d : ℕ → ℝ) (i : ℝ → ℕ) : Prop :=
  (∀ R > 0, Summable (grid a R φ) ∧ Bands a (grid a R φ) T u d i) ∧
  Tendsto (M u) (𝓝[<] T) atTop ∧
  ∀ x₀ : ℝ, 0 < φ x₀ → MonotoneOn φ (Ici x₀) →
  (∀ᶠ t in 𝓝[<] T, IntegrableOn (fun y => φ y / y^2) (Ioi (M u t)) ∧
      0 < continuousTail φ (M u t)) ∧
  Comparable (𝓝[<] T) (fun t => T-t) (fun t => continuousTail φ (M u t))

/-- The uniform comparison at frequencies above a logarithmic threshold. -/
def LogTail (φ : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 < B ∧
    ∀ x ≥ (1 : ℝ), ∀ y ≥ (1 : ℝ), B * φ x ≤ log y →
      log y * (φ y / y) ≤ ε * (φ x / x)

/-- Three conditions on the original weight above frequency one. -/
structure NaturalWeight (φ : ℝ → ℝ) : Prop where
  growth : ∃ b > (1 : ℝ), ∀ x ≥ (1 : ℝ), 2 * φ x ≤ φ (b*x)
  durations : ∃ C > (0 : ℝ), ∀ x ≥ (1 : ℝ), ∀ y ≥ x,
    φ y / y ≤ C * (φ x / x)
  tail : LogTail φ

/-- Constant extension below the first physical frequency. -/
def physicalWeight (φ : ℝ → ℝ) (x : ℝ) := φ (max 1 x)

/-- A single geometric ratio works for every profile that passes the scalar test. -/
theorem general_string :
    ∃ a : ℝ, 1 < a ∧ a < 18/5 ∧ ∀ L : Shift, L.Square a →
      ∀ φ : ℝ → ℝ, Window a L φ →
      ∃ T u₀ u₁ u f g d i, Outcome φ T u₀ u₁ u f g ∧
        Bands a L.w T u d i ∧ Correspondence a φ T u d i := by sorry

/-- Realization under hypotheses stated directly on the weight. -/
theorem natural_string :
    ∃ a : ℝ, 1 < a ∧ a < 18/5 ∧ ∀ φ : ℝ → ℝ, 0 < φ 1 → NaturalWeight φ →
      ∃ T u₀ u₁ u f g d i, Outcome φ T u₀ u₁ u f g ∧
        Correspondence a (physicalWeight φ) T u d i := by sorry

section
variable {φ : ℝ → ℝ}

/-- The test characterizes representability on some geometric grid. -/
theorem physicalWeight_iff :
    (0 < φ 1 ∧ NaturalWeight φ) ↔
      ∃ a : ℝ, 1 < a ∧ ∃ L : Shift, L.Square a ∧ Window a L (physicalWeight φ) := by sorry

end

/-- The logarithm floored at one for small arguments. -/
def logFloor (x : ℝ) : ℝ := log (max (exp 1) x)

/-- Repeated exponentials of one, for the domain of iterated logarithms. -/
def tower : ℕ → ℝ
  | 0 => 1
  | n+1 => exp (tower n)

/-- The product of logarithmic factors at a given depth. -/
def iterFactor (q : ℝ) : ℕ → ℝ → ℝ
  | 0, x => x ^ (q - 1)
  | n+1, x => logFloor x * iterFactor q n (logFloor x)

/-- The near-analytic weight with n single factors and final exponent q. -/
def iterWeight (q : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  x / (logFloor x * iterFactor q n (logFloor x))

/-- The shifted two-logarithm weight on all positive frequencies. -/
def doubleWeight (q x : ℝ) :=
  x / (log (exp 1 + x) * log (log (exp (exp 1) + x)) ^ q)

/-- Simultaneous rates at the indicated depth of iterated logarithms. -/
def IteratedRates (q : ℝ) (n : ℕ) (T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ σ : ℝ, 0 < σ → Comparable (𝓝[<] T) (fun t => log^[n+1] (Z σ u t))
    (fun t => (T-t) ^ (-1 / (q-1)))) ∧
  Comparable (𝓝[<] T) (fun t => log^[n+1] (M u t))
    (fun t => (T-t) ^ (-1 / (q-1))) ∧
  Comparable (𝓝[>] (0:ℝ)) (fun h => log^[n+1] (I T u h))
    (fun h => h ^ (-1 / (q-1)))

/-- Attainment at every finite logarithmic depth for q strictly above one. -/
theorem iterated_string (n : ℕ) (q : ℝ) (hq : 1 < q) :
    ∃ T u₀ u₁ u f g, Outcome (iterWeight q n) T u₀ u₁ u f g ∧
      IteratedRates q n T u := by sorry

/-- The two-logarithm case with shifts retained exactly. -/
theorem double_string (q : ℝ) (hq : 1 < q) :
    ∃ T u₀ u₁ u f g, Outcome (doubleWeight q) T u₀ u₁ u f g ∧
      IteratedRates q 1 T u := by sorry

section
variable {d : ℕ} {q r T : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

/-- Necessity of the strict threshold and of both growth orders. -/
theorem iter_necessary (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hr : 0 < r) (hw : Data (iterWeight q d) r u₀ u₁) (hb : unbounded T u) :
    1 < q ∧
    (∃ c > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), tower (d+1) < I T u h ∧
      c * h ^ (-1 / (q-1)) ≤ log^[d+1] (I T u h)) ∧
    (∃ c > 0, ∃ᶠ h in 𝓝[>] (0:ℝ), h < T ∧ tower (d+1) < M u (T-h) ∧
      c * h ^ (-1 / (q-1)) ≤ log^[d+1] (M u (T-h))) := by sorry

/-- Necessity with the shifted two-logarithm weight. -/
theorem double_necessary (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hr : 0 < r) (hw : Data (doubleWeight q) r u₀ u₁) (hb : unbounded T u) :
    1 < q ∧
    (∃ c > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), 1 < I T u h ∧
      c * h ^ (-1 / (q-1)) ≤ log (log (I T u h))) ∧
    (∃ c > 0, ∃ᶠ h in 𝓝[>] (0:ℝ), h < T ∧ 1 < M u (T-h) ∧
      c * h ^ (-1 / (q-1)) ≤ log (log (M u (T-h)))) := by sorry

end

open Escape

section
variable {T σ : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ} {p q : ℕ → ℝ}

/-- Finiteness of the first frequency moment in the weak limit. -/
def Critical (p q : ℕ → ℝ) : Prop :=
  Summable (fun n => freq n * (p n^2 + q n^2))

/-- Boundedness is equivalent to a full-energy trace with finite first moment. -/
theorem TracePair.bounded_iff (h : TracePair T u p q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) :
    ¬ unbounded T u ↔ phaseEnergy 1 p q = doubledEnergy u 0 ∧ Critical p q := by sorry

end
section
variable {T : ℝ} {p q : ℕ → ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

/-- Finiteness of the moment weighted by the square root of the physical frequency. -/
def EighthMoment (p q : ℕ → ℝ) : Prop :=
  Summable (fun n => √(freq n) * (p n^2 + q n^2))

/-- The trace criterion also holds with only the half-frequency moment. -/
theorem TracePair.bounded_iff_eighth (h : TracePair T u p q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) :
    ¬ unbounded T u ↔ phaseEnergy 1 p q = doubledEnergy u 0 ∧ EighthMoment p q := by sorry

end
section
variable {T σ : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

/-- The norm grows faster than the reciprocal remaining time without any weight hypothesis. -/
theorem universal_mass (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hb : unbounded T u) :
    Tendsto (fun d => d*M u (T-d)) (𝓝[>] (0:ℝ)) atTop := by sorry

/-- All spectral moments of order at least one quarter exceed the energy scaling in the limit. -/
theorem universal_sobolev (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hb : unbounded T u) (hσ : 1/4 ≤ σ) :
    Tendsto (fun d => d^(4*σ) * Z σ u (T-d)) (𝓝[>] (0:ℝ)) atTop := by sorry

/-- Full divergence already holds for every order strictly above one eighth. -/
theorem universal_fractional (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hb : unbounded T u) (hσ : 1/8 < σ) :
    Tendsto (fun d => d^(4*σ) * Z σ u (T-d)) (𝓝[>] (0:ℝ)) atTop := by sorry

end

/-- Gevrey derivative estimates with all even derivatives zero at both endpoints. -/
structure SpatialGevrey (s : ℝ) (f : ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ f (Icc 0 π)
  boundary : ∀ j : ℕ, iteratedDerivWithin (2*j) f (Icc 0 π) 0 = 0 ∧
    iteratedDerivWithin (2*j) f (Icc 0 π) π = 0
  bounds : ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ (k : ℕ) x, x ∈ Icc 0 π →
    |iteratedDerivWithin k f (Icc 0 π) x| ≤ C * A^k * (k.factorial:ℝ)^s

/-- The precise derivative scale associated with a candidate radius R. -/
def SpatialScale (s R : ℝ) (f : ℝ → ℝ) : Prop :=
  SpatialGevrey s f ∧ ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) x, x ∈ Icc 0 π →
    |iteratedDerivWithin k f (Icc 0 π) x| ≤ C * ((s/R)^s)^k * (k.factorial:ℝ)^s

/-- Positive scales common to both components. -/
def spatialRadii (s : ℝ) (f g : ℝ → ℝ) : Set ℝ :=
  {q | 0 < q ∧ SpatialScale s q f ∧ SpatialScale s q g}

section
variable {s r R : ℝ} {f g : ℝ → ℝ}

/-- The common derivative scale has supremum equal to the positive finite spectral radius. -/
theorem Threshold.spatial_radius (h : Threshold (weight (1/s) 0) r R f g)
    (hr : 0 < r) (hs : 0 < s) (hf : ContinuousOn f (Icc 0 π)) (hg : ContinuousOn g (Icc 0 π)) :
    (spatialRadii s f g).Nonempty ∧ BddAbove (spatialRadii s f g) ∧
      sSup (spatialRadii s f g) = radius (weight (1/s) 0) f g := by sorry

end

namespace Dilation

/-- The set of frequencies whose weight divided by frequency is at least h. -/
def levelSet (φ : ℝ → ℝ) (h : ℝ) : Set ℝ := {x | 1 ≤ x ∧ h ≤ φ x / x}

/-- The rightmost frequency in the sense of a supremum. -/
def inverse (φ : ℝ → ℝ) (h : ℝ) : ℝ := sSup (levelSet φ h)

/-- Strictly sublinear growth across one dilation on a monotone tail. -/
structure Upper (φ : ℝ → ℝ) (b D X : ℝ) : Prop where
  base : 1 < b
  pos : 0 < D
  gap : D < b
  start : 0 < X
  initial : 0 < φ X
  mono : MonotoneOn φ (Ici X)
  bound : ∀ x ≥ X, φ (b*x) ≤ D * φ x

/-- Ordinary inverse of the continuous integral tail on its range above X. -/
def tailInverse (φ : ℝ → ℝ) (X : ℝ) : ℝ → ℝ :=
  Function.invFunOn (continuousTail φ) (Ici X)

section
attribute [local instance] Kirchhoff.numeralFour

/-- All growth rates written using the ordinary inverse of the tail. -/
def ExactRates (φ : ℝ → ℝ) (X T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ σ : ℝ, 0 < σ → Comparable (𝓝[<] T) (Z σ u)
    (fun t => tailInverse φ X (T-t) ^ (4*σ))) ∧
  Comparable (𝓝[<] T) (M u) (fun t => tailInverse φ X (T-t)) ∧
  Comparable (𝓝[>] (0:ℝ)) (I T u) (fun h => h * tailInverse φ X h ^ 2)

end

section
variable {φ : ℝ → ℝ} {b D X T r : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

/-- Necessary growth for the ordinary inverse without a lower dilation hypothesis. -/
theorem Upper.necessary_exact (H : Upper φ b D X) (hu : SmoothSolution u T u₀ u₁)
    (hT : 0 < T) (hr : 0 < r) (hw : Data φ r u₀ u₁) (hb : unbounded T u) :
    (∃ c > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), c * (h * tailInverse φ X h ^ 2) < I T u h) ∧
    (∃ c > 0, ∃ᶠ h in 𝓝[>] (0:ℝ), h < T ∧ c * tailInverse φ X h < M u (T-h)) := by sorry

end
end Dilation

section
attribute [local instance] Kirchhoff.numeralFour

/-- Comparisons using level sets of weight divided by frequency. -/
def Dilation.Rates (φ : ℝ → ℝ) (T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ σ : ℝ, 0 < σ → Comparable (𝓝[<] T) (Z σ u)
    (fun t => Dilation.inverse φ (T-t) ^ (4*σ))) ∧
  Comparable (𝓝[<] T) (M u) (fun t => Dilation.inverse φ (T-t)) ∧
  Comparable (𝓝[>] (0:ℝ)) (I T u) (fun h => h * Dilation.inverse φ h ^ 2)

end

section
variable {φ : ℝ → ℝ} {b p D X : ℝ}

/-- A wave attaining both inverse scales under the two dilation bounds. -/
theorem dilation_string (hb : 1 < b) (hp : 1 < p) (hD : D < b)
    (hX : 0 < X) (hφ : 0 < φ X) (hm : MonotoneOn φ (Ici X))
    (hr : ∀ x ≥ X, p * φ x ≤ φ (b*x) ∧ φ (b*x) ≤ D * φ x) :
    ∃ T u₀ u₁ u f g, Outcome φ T u₀ u₁ u f g ∧
      Dilation.Rates φ T u ∧ Dilation.ExactRates φ X T u := by sorry

end

/-- Augmenting the weight by a logarithm costs only a polynomial moment. -/
def flooredWeight (φ : ℝ → ℝ) (K x : ℝ) : ℝ :=
  max (φ x) (1 + K * log x)

/-- A monotone lower bound on the augmented costs at integer frequencies. -/
def costEnvelope (φ : ℝ → ℝ) (K x : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ n, x ≤ freq n ∧ v = freq n * flooredWeight φ K (freq n)}

/-- Infimum of a cost superlevel on a monotone tail. -/
def costInverse (G : ℝ → ℝ) (x₀ s : ℝ) :=
  sInf {x | x₀ ≤ x ∧ s ≤ G x}

section
attribute [local instance] Kirchhoff.numeralTwo

/-- A generalized inverse bound and the resulting sharp integral inequality. -/
def InverseClock (G : ℝ → ℝ) (x₀ z D T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  let N := fun h => costInverse G x₀ (I T u h/z)
  Tendsto N (𝓝[>] (0:ℝ)) atTop ∧
  ∃ B ≥ 0, ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < N h ∧
    M u (T-h)^2 ≤ D * (N h)^2 + B ∧
    IntegrableOn (fun v => G v / v^3) (Ioi (N h)) ∧
    2*z * (∫ v in Ioi (N h), G v / v^3) - I T u h/(N h)^2 ≤ D*h

end

section
attribute [local instance] Kirchhoff.numeralTwo

/-- The positive-part integral as a function of its level. -/
def levelTail (G : ℝ → ℝ) (z B : ℝ) : ℝ :=
  2 * (∫ v in Ioi (0:ℝ), max (z*G v-B) 0 / v^3)

end

/-- Nondecreasing lower envelope of the original weight. -/
def lowerWeight (φ : ℝ → ℝ) (x : ℝ) := sInf (φ '' Ici x)

section
attribute [local instance] Kirchhoff.numeralTwo Kirchhoff.numeralFour

/-- Universal estimates at the sampled inverse, including the improved defect bound. -/
def SampledNecessity (φ : ℝ → ℝ) : Prop :=
  ∀ K ≥ 0, let G := costEnvelope φ K
    Comparable atTop (costTail G) (continuousTail (lowerWeight φ)) ∧
    ∃ c > 0, ∀ {T r z : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ},
      SmoothSolution u T u₀ u₁ → 0 < T → Data φ r u₀ u₁ → unbounded T u → 0 < z → z < 4*r →
      let N := fun h => costInverse G 0 (I T u h/z)
      InverseClock G 0 z (doubledEnergy u 0) T u ∧
      Comparable (𝓝[>] (0:ℝ)) (I T u) (fun h => N h * φ (N h)) ∧
      (∀ᶠ h in 𝓝[>] (0:ℝ), 0 < costTail G (N h) ∧
        c * costTail G (N h) ≤ costTail G (2*N h) ∧
        IntegrableOn (fun v => max (z*G v-I T u h) 0 / v^3) (Ioi 0) ∧
        z * costTail G (2*N h) ≤ levelTail G z (I T u h) ∧
        levelTail G z (I T u h) ≤ z * costTail G (1/2 * N h) ∧
        levelTail G z (I T u h) ≤ doubledEnergy u 0 * h) ∧
      ∀ P Q, TracePair T u P Q → ∀ D > energyDefect u P Q,
        ∀ᶠ h in 𝓝[>] (0:ℝ), M u (T-h)^2 ≤ D * N h ^ 2 ∧
          0 < c*z * costTail G (N h) ∧
          c*z * costTail G (N h) ≤ levelTail G z (I T u h) ∧ levelTail G z (I T u h) ≤ D*h

end

section
attribute [local instance] Kirchhoff.numeralFour

/-- Simultaneous attainment of the sampled scale and the integral estimate. -/
def SampledRates (φ : ℝ → ℝ) (T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  Tendsto (M u) (𝓝[<] T) atTop ∧
  Comparable (𝓝[>] (0:ℝ)) (I T u) (fun h => M u (T-h) * φ (M u (T-h))) ∧
  ∀ K ≥ 0, ∀ z > 0,
    let G := costEnvelope φ K
    let N := fun t => costInverse G 0 (I T u (T-t)/z)
    Tendsto N (𝓝[<] T) atTop ∧
    Comparable (𝓝[<] T) (M u) N ∧
    (∀ σ > 0, Comparable (𝓝[<] T) (Z σ u) (fun t => (N t)^(4*σ))) ∧
    Comparable (𝓝[<] T) (fun t => T-t) (fun t => costTail G (M u t)) ∧
    Comparable (𝓝[<] T) (fun t => T-t) (fun t => costTail G (N t)) ∧
    (∀ᶠ t in 𝓝[<] T, IntegrableOn (fun v => max (z*G v-I T u (T-t)) 0 / v^3) (Ioi 0)) ∧
    Comparable (𝓝[<] T) (fun t => T-t) (fun t => levelTail G z (I T u (T-t)))

end

/-- Both directions of the sampled clock comparison on one grid. -/
theorem sampled_string :
    ∃ a : ℝ, 1 < a ∧ a < 18/5 ∧ ∀ L : Shift, L.Square a →
      ∀ φ : ℝ → ℝ, Window a L φ → SampledNecessity φ ∧
      ∃ T u₀ u₁ u f g d i, Outcome φ T u₀ u₁ u f g ∧ Bands a L.w T u d i ∧
        Correspondence a φ T u d i ∧ SampledRates φ T u := by sorry

/-- The same sampled comparison under conditions on the physical weight. -/
theorem natural_sampled_string :
    ∃ a : ℝ, 1 < a ∧ a < 18/5 ∧ ∀ φ : ℝ → ℝ, 0 < φ 1 → NaturalWeight φ →
      SampledNecessity φ ∧ ∃ T u₀ u₁ u f g d i, Outcome φ T u₀ u₁ u f g ∧
        Correspondence a (physicalWeight φ) T u d i ∧ SampledRates φ T u := by sorry

/-- Ceiling extension, equal to the given sequence at each physical frequency. -/
def integerExtension (v : ℕ → ℝ) (x : ℝ) := v ⌈x⌉₊

section
attribute [local instance] Kirchhoff.numeralTwo

/-- A test using only positive integer frequencies. -/
structure IntegerWeight (v : ℕ → ℝ) : Prop where
  base : 0 < v 1
  growth : ∃ b : ℕ, 2 ≤ b ∧ ∀ n : ℕ, 1 ≤ n → 2 * v n ≤ v (b*n)
  durations : ∃ C > (0:ℝ), ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, n ≤ m → v m / m ≤ C * (v n / n)
  tail : ∀ ε > (0:ℝ), ∃ B > (0:ℝ), ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, 1 ≤ m →
    B * v n ≤ log m → log m * (v m / m) ≤ ε * (v n / n)

end

/-- Window estimates restricted to physical frequencies. -/
def IntegerWindow (a : ℝ) (L : Shift) (v : ℕ → ℝ) : Prop :=
  ∀ V > 0, ∀ U > 0, ∃ c > 0, ∃ C > 0, ∀ j n : ℕ, 1 ≤ n →
    V * a^j ≤ n → (n:ℝ) ≤ U * a^j →
    c * (a^j * L.w j) ≤ v n ∧ v n ≤ C * (a^j * L.w j)

/-- Summand at the positive physical frequency k+1. -/
def integerTerm (v : ℕ → ℝ) (k : ℕ) := v (k+1) / freq k ^ 2

/-- Series over frequencies strictly greater than x, for x nonnegative. -/
def integerTail (v : ℕ → ℝ) (x : ℝ) := ∑' k : ℕ, integerTerm v (⌊x⌋₊ + k)

section
attribute [local instance] Kirchhoff.numeralFour

/-- Discrete tail bound for every smooth solution with unbounded norm. -/
def IntegerNecessity (v : ℕ → ℝ) : Prop :=
  Summable (integerTerm v) ∧
  ∀ K ≥ 0,
    let G := costEnvelope (integerExtension v) K
    Comparable atTop (costTail G) (integerTail v) ∧
    ∃ c > 0, ∀ {T r z : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ},
      SmoothSolution u T u₀ u₁ → 0 < T → Data (integerExtension v) r u₀ u₁ →
      unbounded T u → 0 < z → z < 4*r →
      let N := fun h => costInverse G 0 (I T u h/z)
      ∀ P Q, TracePair T u P Q → ∀ D > energyDefect u P Q,
        ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < integerTail v (N h) ∧
          c*z * integerTail v (N h) ≤ D*h

end

/-- Attainment at the actual norm and at the integral cutoff. -/
def IntegerRates (v : ℕ → ℝ) (T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  Comparable (𝓝[<] T) (fun t => T-t) (fun t => integerTail v (M u t)) ∧
  ∀ K ≥ 0, ∀ z > 0,
    let G := costEnvelope (integerExtension v) K
    let N := fun t => costInverse G 0 (I T u (T-t)/z)
    Comparable (𝓝[<] T) (fun t => T-t) (fun t => integerTail v (N t))

section
variable {v : ℕ → ℝ}

/-- Equivalence with representability on some grid. -/
theorem integerWeight_iff_window :
    IntegerWeight v ↔ ∃ a : ℝ, 1 < a ∧ ∃ L : Shift, L.Square a ∧ IntegerWindow a L v := by sorry

/-- Equivalence with representability on every grid. -/
theorem integerWeight_iff_every_window :
    IntegerWeight v ↔ ∀ a : ℝ, 1 < a → ∃ L : Shift, L.Square a ∧ IntegerWindow a L v := by sorry

end

/-- Necessary and achieved rates stated using the series of integer samples. -/
theorem integer_tail_string {v : ℕ → ℝ} (h : IntegerWeight v) :
    SampledNecessity (integerExtension v) ∧ IntegerNecessity v ∧
    ∃ T u₀ u₁ u f g, Outcome (integerExtension v) T u₀ u₁ u f g ∧
      SampledRates (integerExtension v) T u ∧ IntegerRates v T u := by sorry

end Sharp

end Kirchhoff
