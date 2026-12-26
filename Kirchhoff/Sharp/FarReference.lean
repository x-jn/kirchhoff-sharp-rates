module

public import Kirchhoff.Sharp.FarRecurrent

@[expose] public section

/-!
# Reference stiffness of a period

Each return contributes its actual measured duration and stiffness integral.
For the reference ratio only, the counts are replaced by their leading
values after extracting the common duration of the first generation.
The incoming half on the last edge receives the factor a in edge time.
-/

noncomputable section
namespace Kirchhoff.Gevrey.FarBlock

open Cascade Cascade.Trial Finset Averaging
open MeanTransfer.Path (cut)

variable {a M d C : ℝ} {N P e j : ℕ} {w : ℕ → ℕ} {T I u F G : ℕ → ℝ}

/-- The pointwise bounds needed from the stopped arcs. -/
structure Readings (N : ℕ) (w : ℕ → ℕ) (T I : ℕ → ℝ) (M d : ℝ) : Prop where
  one : 1 ≤ M
  pos : 0 < d
  waits : ∀ m ≤ 4*N, 0 < w m
  time : ∀ k < cut w N, d ≤ T k ∧ T k ≤ M
  integral : ∀ k < cut w N, M⁻¹ * T k ≤ I k ∧ I k ≤ M * T k

def weight (a : ℝ) (e : ℕ) : ℝ := if (e+1)/4 = e/4 then 1 else a

def edgeValue (a : ℝ) (w : ℕ → ℕ) (F : ℕ → ℝ) (e : ℕ) : ℝ :=
  halfMean w F e true + weight a e * halfMean w F e false

def model (a : ℝ) (w : ℕ → ℕ) (F : ℕ → ℝ) (P j : ℕ) : ℝ :=
  ∑ r ∈ range (4*P), edgeValue a w F (4*j+r)

def reference (a : ℝ) (w : ℕ → ℕ) (T I : ℕ → ℝ) (P j : ℕ) : ℝ :=
  model a w I P j / model a w T P j

def slope (a M d C : ℝ) (P : ℕ) : ℝ :=
  (1 + M) * ((4*P : ℕ) * ((1+a) * C)) / d

theorem weight_bounds (ha : 1 < a) (e : ℕ) : 1 ≤ weight a e ∧ weight a e ≤ a := by
  unfold weight
  split
  · exact ⟨le_rfl,ha.le⟩
  · exact ⟨ha.le,le_rfl⟩

theorem weight_shift (a : ℝ) (e P : ℕ) : weight a (e+4*P) = weight a e := by
  unfold weight
  split <;> split <;> first | rfl | omega

theorem weight_pow (a : ℝ) (e : ℕ) :
    a^(e/4) * weight a e = a^((e+1)/4) := by
  unfold weight
  split
  · rename_i h
    rw [h, mul_one]
  · rw [show (e+1)/4 = e/4+1 by omega, pow_succ]

theorem half_valid (he : e < 4*N) {out : Bool} {i : ℕ} (hi : i < count w e out) :
    start w e out + i < cut w N := by
  apply lt_of_lt_of_le _ ((offset_strictMono w).monotone (show e+1 ≤ 4*N from he))
  rw [offset_succ, Trial.length]
  cases out <;> simp [count, start] at hi ⊢ <;> omega

theorem halfMean_mul (w : ℕ → ℕ) (F : ℕ → ℝ) (e : ℕ) (out : Bool) (r : ℝ) :
    halfMean w (fun k => r * F k) e out = r * halfMean w F e out :=
  average_mul ..

theorem model_mul (a : ℝ) (w : ℕ → ℕ) (F : ℕ → ℝ) (P j : ℕ) (r : ℝ) :
    model a w (fun k => r * F k) P j = r * model a w F P j := by
  unfold model
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro k _
  rw [edgeValue, edgeValue, halfMean_mul, halfMean_mul]
  ring

theorem model_mono (ha : 1 < a) (hj : j+P ≤ N) (h : ∀ k < cut w N, F k ≤ G k) :
    model a w F P j ≤ model a w G P j := by
  apply sum_le_sum
  intro r hr
  have he : 4*j+r < 4*N := by have := mem_range.mp hr; omega
  have hh (out : Bool) : halfMean w F (4*j+r) out ≤ halfMean w G (4*j+r) out :=
    average_mono fun i hi => h _ (half_valid he hi)
  exact add_le_add (hh true) (mul_le_mul_of_nonneg_left (hh false)
    (zero_le_one.trans (weight_bounds ha _).1))

namespace Readings

theorem positive (h : Readings N w T I M d) : 0 < M := zero_lt_one.trans_le h.one

theorem count_pos (h : Readings N w T I M d) (he : e < 4*N) (out : Bool) :
    0 < count w e out := h.waits _ (by split <;> omega)

theorem half_time (h : Readings N w T I M d) (he : e < 4*N) (out : Bool) :
    d ≤ halfMean w T e out ∧ halfMean w T e out ≤ M :=
  ⟨le_average (h.count_pos he out) fun _ hi => (h.time _ (half_valid he hi)).1,
    average_le (h.count_pos he out) fun _ hi => (h.time _ (half_valid he hi)).2⟩

theorem edge_time (h : Readings N w T I M d) (ha : 1 < a) (he : e < 4*N) :
    d ≤ edgeValue a w T e ∧ edgeValue a w T e ≤ (1+a)*M := by
  obtain ⟨hl,hu⟩ := h.half_time he true
  obtain ⟨hl',hu'⟩ := h.half_time he false
  have hp := zero_le_one.trans (weight_bounds ha e).1
  constructor
  · exact hl.trans (le_add_of_nonneg_right (mul_nonneg hp (h.pos.le.trans hl')))
  · rw [add_mul,one_mul]
    exact add_le_add hu (mul_le_mul (weight_bounds ha e).2 hu' (h.pos.le.trans hl')
      (zero_lt_one.trans ha).le)

theorem model_time (h : Readings N w T I M d) (ha : 1 < a) (hP : 0 < P)
    (hj : j+P ≤ N) :
    d ≤ model a w T P j ∧ model a w T P j ≤ (4*P : ℕ) * ((1+a)*M) := by
  have hl (r : ℕ) (hr : r ∈ range (4*P)) : 4*j+r < 4*N := by
    have := mem_range.mp hr
    omega
  constructor
  · have h₀ : 0 ∈ range (4*P) := mem_range.mpr (by omega)
    apply (h.edge_time ha (hl 0 h₀)).1.trans
    exact single_le_sum (f := fun r => edgeValue a w T (4*j+r))
      (fun r hr => h.pos.le.trans (h.edge_time ha (hl r hr)).1) h₀
  · apply (sum_le_sum (s := range (4*P))
      (fun r hr => (h.edge_time ha (hl r hr)).2)).trans_eq
    rw [sum_const, card_range, nsmul_eq_mul]

theorem admissible (h : Readings N w T I M d) (ha : 1 < a) (hP : 0 < P) (hj : j+P ≤ N) :
    Admissible M (reference a w T I P j) := by
  have hp := h.pos.trans_le (h.model_time ha hP hj).1
  have h₁ := model_mono ha hj (F := fun k => M⁻¹ * T k) (fun k hk => (h.integral k hk).1)
  have h₂ := model_mono ha hj (G := fun k => M * T k) (fun k hk => (h.integral k hk).2)
  rw [model_mul] at h₁ h₂
  exact ⟨(le_div_iff₀ hp).mpr h₁, (div_le_iff₀ hp).mpr h₂⟩

theorem cancel (h : Readings N w T I M d) (ha : 1 < a) (hP : 0 < P) (hj : j+P ≤ N) :
    reference a w T I P j * model a w T P j = model a w I P j :=
  div_mul_cancel₀ _ (h.pos.trans_le (h.model_time ha hP hj).1).ne'

end Readings

theorem model_drift (ha : 1 < a) (hC : 0 ≤ C) (hu : Antitone u)
    (hj₀ : 0 < j) (hj : j+P+P ≤ N)
    (hf : ∀ e : ℕ, 4 ≤ e → e + 4*P < 4*N → ∀ out : Bool,
      |halfMean w F e out - halfMean w F (e+4*P) out| ≤ C * u (e/4)) :
    |model a w F P j - model a w F P (j+P)| ≤ (4*P : ℕ) * ((1+a)*C*u j) := by
  unfold model
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _r ∈ range (4*P), (1+a)*C*u j := by
      apply sum_le_sum
      intro r hr
      have := mem_range.mp hr
      let e := 4*j+r
      have haway : 4 ≤ e := by unfold e; omega
      have he : e + 4*P < 4*N := by unfold e; omega
      have hu' := hu (show j ≤ e/4 by unfold e; omega)
      have hh (out : Bool) : |halfMean w F e out - halfMean w F (e+4*P) out| ≤ C * u j :=
        (hf e haway he out).trans (mul_le_mul_of_nonneg_left hu' hC)
      rw [show 4*(j+P)+r = e+4*P by unfold e; omega]
      change |edgeValue a w F e - edgeValue a w F (e+4*P)| ≤ _
      rw [edgeValue, edgeValue, weight_shift, add_sub_add_comm, ← mul_sub]
      apply (abs_add_le ..).trans
      rw [abs_mul, abs_of_nonneg (zero_le_one.trans (weight_bounds ha e).1)]
      apply (add_le_add (hh true) (mul_le_mul (weight_bounds ha e).2 (hh false)
        (abs_nonneg _) (zero_lt_one.trans ha).le)).trans_eq
      ring
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

theorem Recurrent.reference_drift (h : Recurrent P N w T I u C)
    (hr : Readings N w T I M d) (ha : 1 < a) (hP : 0 < P) (hC : 0 ≤ C)
    (hu : Antitone u) (hj₀ : 0 < j) (hj : j+P+P ≤ N) :
    |reference a w T I P (j+P) - reference a w T I P j| ≤ slope a M d C P * u j := by
  have ht := model_drift ha hC hu hj₀ hj h.time
  have hi := model_drift ha hC hu hj₀ hj h.integral
  have hb := hr.admissible ha hP hj
  have hx : |reference a w T I P (j+P)| ≤ M := (abs_of_pos (hb.pos hr.one)).le.trans hb.2
  have hj' : j+P ≤ N := (Nat.le_add_right ..).trans hj
  have hd := (hr.model_time ha hP hj').1
  rw [abs_sub_comm, slope, div_mul_eq_mul_div, le_div_iff₀ hr.pos]
  apply (mul_le_mul_of_nonneg_left hd (abs_nonneg _)).trans
  rw [← abs_of_pos (hr.pos.trans_le hd), ← abs_mul]
  have he : (reference a w T I P j - reference a w T I P (j+P)) * model a w T P j =
      (model a w I P j - model a w I P (j+P)) -
      reference a w T I P (j+P) * (model a w T P j - model a w T P (j+P)) := by
    rw [sub_mul, mul_sub, hr.cancel ha hP hj', hr.cancel ha hP hj]
    ring
  rw [he]
  apply (abs_sub ..).trans
  rw [abs_mul]
  apply (add_le_add hi (mul_le_mul hx ht (abs_nonneg _) hr.positive.le)).trans_eq
  ring

end Kirchhoff.Gevrey.FarBlock

#print axioms Kirchhoff.Gevrey.FarBlock.Readings.admissible
#print axioms Kirchhoff.Gevrey.FarBlock.Recurrent.reference_drift
