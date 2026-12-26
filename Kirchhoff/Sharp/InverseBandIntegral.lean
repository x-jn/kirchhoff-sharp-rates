module

public import Kirchhoff.Sharp.DilationMass

@[expose] public section

/-!
# The full cost relation for constructed bands

The integrated mass is comparable to the actual cost M φ(M) at every
sufficiently late time. Only the window comparison is imposed on φ.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary Gevrey
open scoped Topology

variable {a T σ : ℝ} {L : Shift} {d : ℕ → ℝ} {i : ℝ → ℕ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ φ : ℝ → ℝ}

theorem Bands.weight_at_mass (h : Bands a L.w T u d i) (ha : 1 < a) (hT : 0 < T)
    (hw : Window a L φ) :
    Comparable (𝓝[<] T) (fun t => φ (M u t)) (fun t => a^(i t) * L.w (i t)) := by
  obtain ⟨V,hV,U,hU,hm⟩ := h.mass ha hT
  obtain ⟨m,hm',C,hC,hφ⟩ := hw V hV U hU
  exact ⟨m,hm',C,hC,hm.mono fun t ht => hφ (i t) _ ht.1 ht.2⟩

theorem Bands.integral_cost (h : Bands a L.w T u d i) (ha : 1 < a)
    (hg : 1 ≤ a * L.d) (hw : Window a L φ)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) :
    Comparable (𝓝[<] T) (fun t => I T u (T-t)) (fun t => M u t * φ (M u t)) := by
  have ha' := one_pos.trans ha
  have hmul := (h.mass ha hT).mul (h.weight_at_mass ha hT hw)
    (Eventually.of_forall fun _ => (pow_pos ha' _).le)
    (Eventually.of_forall fun _ => (mul_pos (pow_pos ha' _) (L.positive _)).le)
  apply (h.integrated_of_step ha hg hT hu).trans
  exact hmul.symm.congr (Eventually.of_forall fun t => by ring) EventuallyEq.rfl

theorem Bands.remaining_cost (h : Bands a L.w T u d i) (ha : 1 < a)
    (hg : 1 ≤ a * L.d) (hw : Window a L φ)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) :
    Comparable (𝓝[>] (0:ℝ)) (I T u) (fun x => M u (T-x) * φ (M u (T-x))) := by
  obtain ⟨m,hm,C,hC,he⟩ := h.integral_cost ha hg hw hu hT
  exact ⟨m,hm,C,hC,Flow.remaining_eventually (T := T)
    (P := fun x t => m * (M u t * φ (M u t)) ≤ I T u x ∧
      I T u x ≤ C * (M u t * φ (M u t))) he⟩

theorem Bands.moment_at_mass (h : Bands a L.w T u d i) (ha : 1 < a)
    (hT : 0 < T) (hσ : 0 < σ) :
    Comparable (𝓝[<] T) (Z σ u) (fun t => (M u t)^(4*σ)) := by
  have ha' := one_pos.trans ha
  exact (h.moment hT hσ).trans ((h.mass ha hT).rpow
    (Eventually.of_forall fun _ => pow_pos ha' _) _).symm

#print axioms Bands.integral_cost
#print axioms Bands.remaining_cost
#print axioms Bands.moment_at_mass

end Kirchhoff.Sharp
