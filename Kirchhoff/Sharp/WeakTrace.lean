module

public import Kirchhoff.Sharp.WeakTraceData
public import Kirchhoff.Sharp.WeakTraceModes

@[expose] public section

/-!
# A nonzero terminal vector for every nonzero smooth solution

The finite-coordinate limits use only the equations of the fixed modes.
Positivity is checked before taking any infinite sums at the terminal time.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary Escape
open scoped Topology

variable {T : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ} {p q : ℕ → ℝ}

/-- Terminal energy coordinates, with p the weighted displacement and q
the velocity. Both use the original physical units. -/
structure TracePair (T : ℝ) (u : ℝ → ℝ → ℝ) (p q : ℕ → ℝ) : Prop where
  coord : ∀ n, Tendsto (fun t => freq n * coeff (u t) n) (𝓝[<] T) (𝓝 (p n)) ∧
    Tendsto (fun t => coeff (velocity u t) n) (𝓝[<] T) (𝓝 (q n))
  psum : Summable (fun n => p n ^ 2)
  qsum : Summable (fun n => q n ^ 2)
  bound : phaseEnergy 1 p q ≤ doubledEnergy u 0

theorem trace_pair (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) :
    ∃ p q, TracePair T u p q := by
  choose p q hp hq using fixed_limits (valid hu hT)
  have hmem : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T := Ico_mem_nhdsLT hT
  have hs := hmem.mono (phase_sums hu)
  have he := hmem.mono (phase_eq hu)
  have h₁ (n : ℕ) : Tendsto (fun t => freq n * coeff (u t) n) (𝓝[<] T) (𝓝 (p n)) := hp n
  have h₂ (n : ℕ) : Tendsto (fun t => coeff (velocity u t) n) (𝓝[<] T) (𝓝 (q n)) := hq n
  obtain ⟨h₃,h₄⟩ := trace_summable one_pos h₁ h₂ hs he
  exact ⟨p,q,fun n => ⟨h₁ n,h₂ n⟩,h₃,h₄,trace_energy_le one_pos h₁ h₂ hs he⟩

theorem TracePair.unique (h : TracePair T u p q) {p' q' : ℕ → ℝ} (h' : TracePair T u p' q') :
    p = p' ∧ q = q' :=
  ⟨funext fun n => tendsto_nhds_unique (h.coord n).1 (h'.coord n).1,
   funext fun n => tendsto_nhds_unique (h.coord n).2 (h'.coord n).2⟩

private theorem phase_pos_iff (hp : Summable (fun n => p n ^ 2))
    (hq : Summable (fun n => q n ^ 2)) :
    0 < phaseEnergy 1 p q ↔ ∃ n, 0 < p n ^ 2 + q n ^ 2 := by
  constructor
  · intro h
    by_contra! hn
    have h₁ (n : ℕ) : p n ^ 2 = 0 := by linarith only [hn n, sq_nonneg (p n), sq_nonneg (q n)]
    have h₂ (n : ℕ) : q n ^ 2 = 0 := by linarith only [hn n, sq_nonneg (p n), sq_nonneg (q n)]
    simp [phaseEnergy, h₁, h₂] at h
  · rintro ⟨n,hn⟩
    have h₁ := hp.le_tsum n (fun _ _ => sq_nonneg _)
    have h₂ := hq.le_tsum n (fun _ _ => sq_nonneg _)
    unfold phaseEnergy
    linarith only [hn, h₁, h₂, sq_nonneg (∑' n, p n ^ 2)]

/-- The support of a modal pair is preserved all the way to its limit. -/
theorem TracePair.mode_pos_iff (h : TracePair T u p q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (n : ℕ) {t : ℝ} (ht : t ∈ Ico 0 T) :
    0 < p n ^ 2 + q n ^ 2 ↔ 0 < (freq n * coeff (u t) n)^2 + coeff (velocity u t) n ^ 2 := by
  obtain ⟨hl,hu'⟩ := fixed_limit_compare (valid hu hT) n ht (h.coord n).1 (h.coord n).2
  have he : (Flow.physical T u).e n t =
      (freq n * coeff (u t) n)^2 + coeff (velocity u t) n ^ 2 := by
    simp only [Flow.e, Flow.physical, mul_pow, add_comm]
  rw [← he]
  exact ⟨fun hh => pos_of_mul_pos_left (hh.trans_le hu') (exp_pos _).le,
    fun hh => pos_of_mul_pos_right (hh.trans_le hl) (exp_pos _).le⟩

theorem TracePair.positive_iff (h : TracePair T u p q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) :
    0 < phaseEnergy 1 p q ↔ 0 < doubledEnergy u 0 := by
  have h₀ : (0:ℝ) ∈ Ico 0 T := ⟨le_rfl,hT⟩
  have hs := phase_sums hu 0 h₀
  rw [← phase_eq hu 0 h₀, phase_pos_iff h.psum h.qsum, phase_pos_iff hs.1 hs.2]
  exact exists_congr fun n => h.mode_pos_iff hu hT n h₀

theorem terminal_coordinates (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hb : unbounded T u) :
    ∃ p q : ℕ → ℝ, (∀ n, Tendsto (fun t => freq n * coeff (u t) n) (𝓝[<] T) (𝓝 (p n)) ∧
      Tendsto (fun t => coeff (velocity u t) n) (𝓝[<] T) (𝓝 (q n))) ∧
      Summable (fun n => p n ^ 2) ∧ Summable (fun n => q n ^ 2) ∧
      0 < phaseEnergy 1 p q ∧ phaseEnergy 1 p q ≤ doubledEnergy u 0 := by
  obtain ⟨p,q,h⟩ := trace_pair hu hT
  exact ⟨p,q,h.coord,h.psum,h.qsum,(h.positive_iff hu hT).mpr ((valid hu hT).E_pos hb),h.bound⟩

end Kirchhoff.Sharp

#print axioms Kirchhoff.Sharp.trace_pair
#print axioms Kirchhoff.Sharp.TracePair.mode_pos_iff
#print axioms Kirchhoff.Sharp.terminal_coordinates
