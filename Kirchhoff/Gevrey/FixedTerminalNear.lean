module

public import Kirchhoff.Gevrey.FixedTerminal
public import Kirchhoff.Gevrey.NearWeights

@[expose] public section

/-!
# The return counts and fixed-energy compactness

The threshold for the smallness of the envelope is independent of the
integer embedding and of every choice of waits above the prescribed lower
bound. Polynomial estimates and exponential moments use only the upper
frequency estimate, whose constant may depend on the embedding.
-/

noncomputable section

namespace Kirchhoff.FixedTerminal

open Cascade (Label)
open Cascade.Frequencies Gevrey.NearWeights Real Filter
open Gevrey.FarSum (profile)
open scoped Topology

variable {a : ℝ} {L : Gevrey.Shift} {J U C r β E : ℝ} {H : ℕ → ℝ} {e : Label ↪ ℕ}

theorem nonneg_envelope (hC : 0 ≤ C) (n : ℕ) : 0 ≤ envelope e H C r n := by
  by_cases hn : n ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hn
    rw [Gevrey.NearWeights.on_label]
    positivity
  · exact (Gevrey.NearWeights.off_label e H C r hn).ge

/-- Each integral power of the physical frequency is summable against
the passive envelope. The integer dilation is fixed at this stage.
The reindexing follows Jianuo Xu, Analysis/GaussianMajorant.rapid,
4b330a2d82b80b1d2d35148af923ff28271aed96 (CC BY 4.0). -/
theorem rapid_envelope (h : Lower a L J H) (hr : 0 < r) (_hU : 0 < U)
    (hf : ∀ i : Label, freq (e i) ≤ U * a^i.1) (hC : 0 ≤ C) (k : ℕ) :
    Summable (fun n => freq n ^ k * envelope e H C r n) := by
  unfold envelope
  rw [fill_map e _ (fun n y => freq n ^ k * y) (by simp), summable_fill_iff]
  have ha := zero_lt_one.trans h.growth
  have hs := h.summable_moment hr (pow_pos ha k)
  have hmaj := (Terminal.GaussianMajorant.summable_labels hs
    (fun j => by positivity)).mul_left (U ^ k * C)
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) hmaj
  · unfold freq
    positivity
  · apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (freq_pos (e i)).le (hf i) k)
      (mul_nonneg hC (exp_pos _).le)).trans_eq
    rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
    ring

/-- Uniformly over embeddings and waits, a single large J makes the
terminal square sum small compared with the conserved energy. -/
theorem small_envelope (ha : 1 < a) (hL : L.Square a) (hr : 0 < r)
    (hE : 0 < E) (C : ℝ) :
    ∀ᶠ J : ℝ in atTop, ∀ H : ℕ → ℝ, Lower a L J H → ∀ e : Label ↪ ℕ,
      2 * (∑' n, envelope e H C r n ^ 2) ≤ E / 2 := by
  let f (j : ℕ) := a^j * profile L j
  have h₁ : Lower a L 1 f := ⟨ha, hL, le_rfl, by intro j; simp [f]⟩
  have hs := Terminal.GaussianMajorant.summable_labels (h₁.summable_decay hr)
    (fun _ => (Real.exp_pos _).le)
  let K := ∑' i : Label, exp (-r * f i.1)
  have hlim : Tendsto (fun J : ℝ => exp (-r * J^2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop_of_neg
      (neg_neg_of_pos hr))
  have hlim' : Tendsto (fun J : ℝ => 2 * (C^2 * exp (-r * J^2) * K)) atTop (𝓝 0) :=
    by simpa using ((hlim.const_mul (C^2)).mul_const K).const_mul 2
  filter_upwards [hlim'.eventually_le_const (half_pos hE)] with J hJ H h e
  apply le_trans _ hJ
  unfold envelope K
  rw [tsum_fill_sq]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← tsum_mul_left]
  have hmaj := hs.mul_left (C^2 * exp (-r * J^2))
  have hle (i : Label) : (C * exp (-r * H i.1)) ^ 2 ≤
      C^2 * exp (-r * J^2) * exp (-r * f i.1) := by
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.decay_sq hr i.1) (sq_nonneg _)
  exact (Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hle hmaj).tsum_le_tsum hle hmaj

#print axioms rapid_envelope
#print axioms small_envelope

end Kirchhoff.FixedTerminal
