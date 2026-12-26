module

public import Kirchhoff.Sharp.NecessaryClock

@[expose] public section

/-!
# The monotone envelope of spectral costs

The weight is sampled only at the Dirichlet frequencies. Any fixed
logarithmic floor is allowed because smooth solutions supply all real
polynomial moments. The infimum over the remaining spectrum gives the
greatest monotone minorant of these sampled costs.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary
open scoped Topology

variable {T r K x x₀ : ℝ} {φ G : ℝ → ℝ} {n : ℕ}
  {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

/-- Insert an arbitrary logarithmic floor in the initial weight. -/
def flooredWeight (φ : ℝ → ℝ) (K x : ℝ) : ℝ :=
  max (φ x) (1 + K * log x)

theorem Data.floor (hw : Data φ r u₀ u₁) (hu : SmoothSolution u T u₀ u₁)
    (hT : 0 < T) (K : ℝ) : Data (flooredWeight φ K) r u₀ u₁ := by
  rw [Data.iff_modal hu]
  let X := Flow.physical T u
  have hs := hw.modal hu
  unfold ModalData at hs
  have hm := smooth_moment hu ⟨le_rfl,hT⟩ (2*r*K)
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (exp_pos _).le (X.e_nonneg ..))
    (fun n => ?_) (hs.add (hm.mul_left (exp (2*r))))
  change exp (2*r*flooredWeight φ K (freq n)) * X.e n 0 ≤
    exp (2*r*φ (freq n)) * X.e n 0 + exp (2*r) * (freq n ^ (2*r*K) * X.e n 0)
  have hx := freq_pos n
  have hn := X.e_nonneg n 0
  rw [flooredWeight]
  rcases le_total (1 + K * log (freq n)) (φ (freq n)) with h|h
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right (by positivity)
  · rw [max_eq_right h, show 2*r*(1 + K*log (freq n)) =
      2*r + log (freq n) * (2*r*K) by ring, exp_add, ← Real.rpow_def_of_pos hx,
      mul_assoc]
    exact le_add_of_nonneg_left (by positivity)

/-- The largest increasing cost below the floored integer costs. -/
def costEnvelope (φ : ℝ → ℝ) (K x : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ n, x ≤ freq n ∧ v = freq n * flooredWeight φ K (freq n)}

private theorem cost_nonempty (φ : ℝ → ℝ) (K x : ℝ) :
    {v : ℝ | ∃ n, x ≤ freq n ∧ v = freq n * flooredWeight φ K (freq n)}.Nonempty := by
  obtain ⟨n,hn⟩ := exists_nat_ge x
  exact ⟨_,n,hn.trans (le_add_of_nonneg_right zero_le_one),rfl⟩

private theorem cost_lower (φ : ℝ → ℝ) (hK : 0 ≤ K) (x : ℝ) :
    x ∈ lowerBounds {v : ℝ | ∃ n, x ≤ freq n ∧ v = freq n * flooredWeight φ K (freq n)} := by
  rintro _ ⟨n,hn,rfl⟩
  have h₁ : 1 ≤ freq n := le_add_of_nonneg_left (Nat.cast_nonneg n)
  exact hn.trans (le_mul_of_one_le_right (freq_pos n).le
    ((le_add_of_nonneg_right (mul_nonneg hK (log_nonneg h₁))).trans (le_max_right ..)))

theorem costEnvelope_le (φ : ℝ → ℝ) (hK : 0 ≤ K) (hn : x ≤ freq n) :
    costEnvelope φ K x ≤ freq n * flooredWeight φ K (freq n) :=
  csInf_le ⟨x,cost_lower φ hK x⟩ ⟨n,hn,rfl⟩

theorem le_costEnvelope (φ : ℝ → ℝ) (hK : 0 ≤ K) (x : ℝ) :
    x ≤ costEnvelope φ K x :=
  le_csInf (cost_nonempty φ K x) (cost_lower φ hK x)

theorem costEnvelope_mono (φ : ℝ → ℝ) (hK : 0 ≤ K) : Monotone (costEnvelope φ K) := by
  intro x y hxy
  apply le_csInf (cost_nonempty φ K y)
  rintro _ ⟨n,hn,rfl⟩
  exact costEnvelope_le φ hK (hxy.trans hn)

theorem costEnvelope_tendsto (φ : ℝ → ℝ) (hK : 0 ≤ K) :
    Tendsto (costEnvelope φ K) atTop atTop :=
  tendsto_atTop_mono (le_costEnvelope φ hK) tendsto_id

theorem costEnvelope_greatest (hm : MonotoneOn G (Ici x₀))
    (hG : ∀ n, x₀ ≤ freq n → G (freq n) ≤ freq n * flooredWeight φ K (freq n))
    (hx : x₀ ≤ x) : G x ≤ costEnvelope φ K x := by
  apply le_csInf (cost_nonempty φ K x)
  rintro _ ⟨n,hn,rfl⟩
  exact (hm hx (hx.trans hn) hn).trans (hG n (hx.trans hn))

#print axioms Data.floor
#print axioms costEnvelope_tendsto
#print axioms costEnvelope_mono
#print axioms costEnvelope_greatest

end Kirchhoff.Sharp
