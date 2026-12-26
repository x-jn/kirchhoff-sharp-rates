module

public import Kirchhoff.Sharp.Basic
public import Kirchhoff.Gevrey.Statement

@[expose] public section
noncomputable section
namespace Kirchhoff.Sharp

section
attribute [local instance] Kirchhoff.numeralTwo

def Data (φ : ℝ → ℝ) (r : ℝ) (f g : ℝ → ℝ) : Prop :=
  Summable (fun n => Real.exp (2 * r * φ (freq n)) *
    (freq n ^ 2 * coeff f n ^ 2 + coeff g n ^ 2))

end

end Kirchhoff.Sharp
