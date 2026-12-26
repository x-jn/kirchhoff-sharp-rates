module

public import Kirchhoff.Gevrey.PatternExist
public import Kirchhoff.Gevrey.FixedArcsClipping

@[expose] public section
noncomputable section
namespace Kirchhoff.Gevrey
open Cascade Trial.ArcTable Filter

variable {B : Box} {K : ℕ}

namespace Pattern
variable (p : Pattern B K)

/-- Choose one integer scale for all modes, counts and cutoff lengths. -/
theorem admissible :
    ∀ᶠ J : ℕ in atTop, ∀ R : ℕ, Real.exp (4 * (J:ℝ)) ≤ R →
      Frequencies.Admissible R p.freq := by
  obtain ⟨η,hη,hs⟩ := p.separation
  simpa only [mul_one] using Frequencies.eventually_admissible B.ha.le B.hL hη zero_lt_one
    (fun i => (p.bounds i).1) hs

include p in
theorem window : B.d / 2 ≤ B.D :=
  (half_le_self B.hd.le).trans
    (EdgeSampling.window_duration p.tag p.family.windows B.hd B.hd.le)

/-- The only finite orbit estimates used after selection of a pattern.
The parameters are chosen before imposing any bound on the size of J. -/
def Realizes : Prop :=
  ∀ ε τ b : ℝ, 0 < ε → 0 < τ → 0 < b → b ≤ 1/4 →
  ∀ᶠ J : ℕ in atTop, ∀ R : ℕ, Real.exp (4 * (J:ℝ)) ≤ R →
    ∀ he : Frequencies.Admissible R p.freq, ∃ P : Systems,
      Systems.Ready p.route.model K (B.base J) he.embedding R B.a B.r (B.H J)
        (B.d / 2) B.D B.β B.E ε τ b P

end Pattern

end Kirchhoff.Gevrey
