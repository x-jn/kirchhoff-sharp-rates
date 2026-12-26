module

public import Kirchhoff.Gevrey.MeanTransferTrial

@[expose] public section

/-!
# Comparing the empirical means of two corresponding half-stays

A half-stay has its own actual integer count. The averages use that count
even for the incoming half of the last edge of a generation. A fixed number
of exceptional returns therefore costs only the reciprocal count.
-/

noncomputable section
namespace Kirchhoff.Gevrey.FarBlock

open Cascade Cascade.Trial Finset

def count (w : ℕ → ℕ) (e : ℕ) (out : Bool) : ℕ :=
  w (if out then e else e+1)

def start (w : ℕ → ℕ) (e : ℕ) (out : Bool) : ℕ :=
  if out then offset w e else offset w e + w e + 1

def average (n : ℕ) (f : ℕ → ℝ) : ℝ := (∑ i ∈ range n, f i) / n

def halfMean (w : ℕ → ℕ) (F : ℕ → ℝ) (e : ℕ) (out : Bool) : ℝ :=
  average (count w e out) (fun i => F (start w e out + i))

/-- Row drift and the reciprocal lower bound on the number of returns. -/
def amplitude (a : ℝ) (L : Shift) (g : ℕ) : ℝ :=
  L.w g + ((a * L.d)⁻¹)^g

/-- T is the duration of a single stopped arc and I its stiffness integral
in the time unit of its edge. P counts generations. Repetition begins after
the initial generation, which cannot lie in a far-future path. -/
structure Recurrent (P N : ℕ) (w : ℕ → ℕ) (T I u : ℕ → ℝ) (C : ℝ) : Prop where
  time : ∀ e : ℕ, 4 ≤ e → e + 4*P < 4*N → ∀ out : Bool,
    |halfMean w T e out - halfMean w T (e+4*P) out| ≤ C * u (e/4)
  integral : ∀ e : ℕ, 4 ≤ e → e + 4*P < 4*N → ∀ out : Bool,
    |halfMean w I e out - halfMean w I (e+4*P) out| ≤ C * u (e/4)

variable {a C D d : ℝ} {L : Shift} {m n : ℕ} {f g r s : ℕ → ℝ}

theorem amplitude_pos (hg : 1 < a * L.d) (i : ℕ) : 0 < amplitude a L i :=
  add_pos (L.positive i) (pow_pos (inv_pos.mpr (zero_lt_one.trans hg)) _)

theorem amplitude_decreasing (hg : 1 < a * L.d) : Antitone (amplitude a L) := by
  intro i j hij
  exact add_le_add (L.decreasing hij)
    (pow_le_pow_of_le_one (inv_pos.mpr (zero_lt_one.trans hg)).le
      (inv_lt_one_of_one_lt₀ hg).le hij)

theorem amplitude_summable (hg : 1 < a * L.d) : Summable (amplitude a L) :=
  L.sums.add (summable_geometric_of_lt_one (inv_pos.mpr (zero_lt_one.trans hg)).le
    (inv_lt_one_of_one_lt₀ hg))

theorem average_mono (h : ∀ i < n, f i ≤ g i) : average n f ≤ average n g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i hi => h i (mem_range.mp hi)) (Nat.cast_nonneg _)

theorem average_const (hn : 0 < n) (x : ℝ) : average n (fun _ => x) = x := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [average, sum_const, card_range, nsmul_eq_mul, mul_div_cancel_left₀ _ hn'.ne']

theorem average_add (n : ℕ) (f g : ℕ → ℝ) :
    average n (fun i => f i + g i) = average n f + average n g := by
  rw [average, sum_add_distrib, add_div]
  rfl

theorem average_mul (n : ℕ) (x : ℝ) (f : ℕ → ℝ) :
    average n (fun i => x * f i) = x * average n f := by
  rw [average, ← Finset.mul_sum, mul_div_assoc]
  rfl

theorem average_le (hn : 0 < n) (h : ∀ i < n, f i ≤ d) : average n f ≤ d :=
  (average_mono (g := fun _ => d) h).trans_eq (average_const hn d)

theorem le_average (hn : 0 < n) (h : ∀ i < n, d ≤ f i) : d ≤ average n f :=
  (average_const hn d).symm.le.trans (average_mono (f := fun _ => d) h)

private theorem average_sub_upper (hn : 0 < n) (hm : 0 < m)
    (h : ∀ i < n, ∀ j < m, f i - g j ≤ C * (r i + s j + d)) :
    average n f - average m g ≤ C * (average n r + average m s + d) := by
  have h₀ : ∀ i < n, f i ≤ average m g + C * (r i + average m s + d) := by
    intro i hi
    have h₁ := le_average (f := fun j => g j + C * (r i + s j + d)) hm
      (d := f i) (fun j hj => (sub_le_iff_le_add'.mp (h i hi j hj)))
    rw [average_add, average_mul, average_add, average_add,
      average_const hm, average_const hm] at h₁
    exact h₁
  have h₂ := average_mono (g := fun i => average m g + C * (r i + average m s + d)) h₀
  rw [average_add, average_const hn, average_mul, average_add, average_add,
    average_const hn, average_const hn] at h₂
  exact sub_le_iff_le_add'.mpr h₂

/-- Pairwise comparison of two lists with different counts. The error on
each list is paid only once in its own arithmetic average. -/
theorem average_sub_le (hn : 0 < n) (hm : 0 < m) (hC : 0 ≤ C)
    (hr : (∑ i ∈ range n, r i) ≤ D) (hs : (∑ j ∈ range m, s j) ≤ D)
    (h : ∀ i < n, ∀ j < m, |f i - g j| ≤ C * (r i + s j + d)) :
    |average n f - average m g| ≤ C * (D / n + D / m + d) := by
  have ha : average n r ≤ D / n := div_le_div_of_nonneg_right hr (Nat.cast_nonneg _)
  have hb : average m s ≤ D / m := div_le_div_of_nonneg_right hs (Nat.cast_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add (add_le_add ha hb) le_rfl) hC)
  rw [abs_sub_le_iff]
  constructor
  · exact average_sub_upper hn hm fun i hi j hj => (le_abs_self _).trans (h i hi j hj)
  · rw [add_comm (average n r)]
    apply average_sub_upper hm hn
    intro j hj i hi
    rw [add_comm (s j)]
    exact (le_abs_self _).trans ((abs_sub_comm _ _).le.trans (h i hi j hj))

/-- The exponential lower bound on counts gives a summable envelope,
without any upper bound on successive ratios of the counts. -/
theorem average_sub_le_amplitude {l : ℕ} (hg : 1 < a * L.d)
    (hn : (a * L.d)^l ≤ (n : ℝ)) (hm : (a * L.d)^l ≤ (m : ℝ))
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hr : (∑ i ∈ range n, r i) ≤ D) (hs : (∑ j ∈ range m, s j) ≤ D)
    (h : ∀ i < n, ∀ j < m, |f i - g j| ≤ C * (r i + s j + L.w l)) :
    |average n f - average m g| ≤ C * (2*D+1) * amplitude a L l := by
  have hg₀ := zero_lt_one.trans hg
  have hp := pow_pos hg₀ l
  have hn₀ : 0 < n := by exact_mod_cast hp.trans_le hn
  have hm₀ : 0 < m := by exact_mod_cast hp.trans_le hm
  apply (average_sub_le hn₀ hm₀ hC hr hs h).trans
  rw [mul_assoc, amplitude, inv_pow]
  apply mul_le_mul_of_nonneg_left _ hC
  apply (add_le_add (add_le_add (div_le_div_of_nonneg_left hD hp hn)
    (div_le_div_of_nonneg_left hD hp hm)) le_rfl).trans
  rw [div_eq_mul_inv]
  linarith only [mul_nonneg hD (L.positive l).le, (inv_pos.mpr hp).le]

end Kirchhoff.Gevrey.FarBlock

#print axioms Kirchhoff.Gevrey.FarBlock.average_sub_le_amplitude
