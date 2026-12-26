module

public import Kirchhoff.Gevrey.Profile

@[expose] public section
noncomputable section
namespace Kirchhoff.Gevrey.FarSum

open Filter

variable {a : ℝ} {L : Shift}

theorem profile_cap (_ha : 1 < a) (hL : L.Good a) (W : ℝ) (hw : 0 ≤ W)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ J : ℝ in atTop, ∀ l : ℕ, ∀ s : Finset ℕ,
      (∑ j ∈ s, min 1 (W * J^2 * a^l * profile L j)) ≤ δ * (J^2 * a^l * profile L l) :=
  hL.cap W hw hd

end Kirchhoff.Gevrey.FarSum
