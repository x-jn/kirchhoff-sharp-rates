module

public import Kirchhoff.Numerals
public import Kirchhoff.Sharp.InverseIntegerTail
public import Kirchhoff.Sharp.InverseIntegerSampled

@[expose] public section

/-!
# Two directions for the tail series on integer frequencies
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary Gevrey
open scoped Topology

variable {v : ℕ → ℝ} {T K : ℝ} {u : ℝ → ℝ → ℝ}

section
attribute [local instance] Kirchhoff.numeralFour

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

def IntegerRates (v : ℕ → ℝ) (T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  Comparable (𝓝[<] T) (fun t => T-t) (fun t => integerTail v (M u t)) ∧
  ∀ K ≥ 0, ∀ z > 0,
    let G := costEnvelope (integerExtension v) K
    let N := fun t => costInverse G 0 (I T u (T-t)/z)
    Comparable (𝓝[<] T) (fun t => T-t) (fun t => integerTail v (N t))

theorem IntegerWeight.sampled_tail (h : IntegerWeight v) (hK : 0 ≤ K) :
    Comparable atTop (costTail (costEnvelope (integerExtension v) K)) (integerTail v) :=
  (h.sampled_necessary K hK).1.trans h.summable_tail.2.symm

theorem IntegerWeight.integer_necessary (h : IntegerWeight v) : IntegerNecessity v := by
  refine ⟨h.summable_tail.1,?_⟩
  intro K hK G
  have hcmp := h.sampled_tail hK
  obtain ⟨m,hm,_,_,hc⟩ := h.sampled_tail hK
  obtain ⟨c,hc',hbound⟩ := (h.sampled_necessary K hK).2
  refine ⟨hcmp,c*m,by positivity,?_⟩
  intro T r z u u₀ u₁ hu hT hd hb hz hz' N P Q hp D hD
  obtain ⟨hN,_,hj,h₁⟩ := hbound hu hT hd hb hz hz'
  have ht : Tendsto N (𝓝[>] (0:ℝ)) atTop := hN.1
  have hpos := (hcmp.symm.comp ht).pos (hj.mono fun _ h₀ => h₀.1)
  filter_upwards [ht.eventually hc,hpos,h₁ P Q hp D hD] with t ht' h₀ h₂
  refine ⟨h₀,?_⟩
  apply le_trans _ (h₂.2.2.1.trans h₂.2.2.2)
  rw [mul_right_comm c m z,mul_assoc (c*z)]
  exact mul_le_mul_of_nonneg_left ht'.1 (mul_pos hc' hz).le

theorem SampledRates.integer_rates (hs : SampledRates (integerExtension v) T u)
    (h : IntegerWeight v) : IntegerRates v T u := by
  obtain ⟨hm,_,h₁⟩ := hs
  constructor
  · obtain ⟨_,_,_,h₂,_⟩ := h₁ 0 le_rfl 1 one_pos
    exact h₂.trans ((h.sampled_tail (K := 0) le_rfl).comp hm)
  intro K hK z hz
  obtain ⟨ht,_,_,_,h₂,_⟩ := h₁ K hK z hz
  exact h₂.trans ((h.sampled_tail hK).comp ht)

#print axioms IntegerWeight.sampled_tail
#print axioms IntegerWeight.integer_necessary
#print axioms SampledRates.integer_rates

end Kirchhoff.Sharp
