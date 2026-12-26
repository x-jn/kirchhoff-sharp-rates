module

public import Kirchhoff.Sharp.ScalarPulseModel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Two quarter turns with mean stiffness one

The soft interval and the stiff interval have opposite signed integral
errors. Either order gives the same time and mean. One order expands
the position by four and the other expands the velocity by four. The
remaining time has unit stiffness and preserves the squared length.
-/

noncomputable section
namespace Kirchhoff.Sharp.ScalarPulse

open Gevrey.Averaging Real Finset

private def turn (k θ : ℝ) (x : State) : State :=
  (x.1 * cos θ + x.2/k * sin θ, x.2 * cos θ - (k*x.1) * sin θ)

private def step (k d : ℝ) (x : State) : State := turn k (k*d) x

private def arc (k d : ℝ) (x : State) : Arc where
  ρ := d
  T := 1
  c := fun _ => k^2
  x := fun t => (turn k (k*d*t) x).1
  v := fun t => (turn k (k*d*t) x).2

variable {k b t u D : ℝ} {x : State}

private theorem arc_valid (hk : 0 < k) (hc : Admissible 4 (k^2))
    (ht : 0 ≤ t) (x : State) : Arc.Valid 4 (arc k t x) := by
  refine ⟨by norm_num,ht,zero_le_one,by norm_num [arc],continuous_const,fun _ _ => hc,?_,?_⟩
  · intro r _
    have h := hasDerivAt_const_mul (x := r) (k*t)
    apply ((h.cos.const_mul x.1).fun_add (h.sin.const_mul (x.2/k))).congr_deriv
    simp only [arc,turn]
    field_simp
    ring
  · intro r _
    have h := hasDerivAt_const_mul (x := r) (k*t)
    apply ((h.cos.const_mul x.2).fun_sub (h.sin.const_mul (k*x.1))).congr_deriv
    simp only [arc,turn]
    field_simp
    ring

private theorem arc_mean (k t : ℝ) (x : State) : (arc k t x).mean = k^2 := by
  simp [Arc.mean,arc,intervalIntegral.integral_const]

private def three (a b c : Arc) : ℕ → Arc
  | 0 => a
  | 1 => b
  | _ => c

private def pulse (k t b u D : ℝ) (x : State) : State :=
  step 1 (D-t-u) (step b u (step k t x))

private theorem full_pulse (hk : 0 < k) (hb : 0 < b) (h₁ : Admissible 4 (k^2))
    (h₂ : Admissible 4 (b^2)) (ht : 0 ≤ t) (hu : 0 ≤ u) (hD : t+u ≤ D)
    (hv : |b^2-k^2| + |1-b^2| ≤ 8) (he : t*(1-k^2) + u*(1-b^2) = 0)
    (x : State) : Full D x (pulse k t b u D x) := by
  let y := step k t x
  let z := step b u y
  let U := three (arc k t x) (arc b u y) (arc 1 (D-t-u) z)
  refine ⟨U,2,⟨⟨?_,?_⟩,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact arc_valid hk h₁ ht x
    · exact arc_valid hb h₂ hu y
    · exact arc_valid zero_lt_one (by norm_num [Admissible]) (by linarith only [hD]) z
  · intro i hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      simp [U,three,arc,turn,z,y,step]
  · intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> rfl
  · intro i hi r _
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      simp only [U,three,arc_mean] <;> rfl
  · simpa [variation,U,Finset.sum_range_succ,three,arc_mean] using hv
  · simp [U,three,arc,turn]
  · simp [U,three,arc,z,y,step,pulse]
  · simp only [blockTime,Finset.sum_range_succ,U,three,arc,sum_range_zero]
    ring
  · simp [blockOffset,Finset.sum_range_succ,U,three,arc_mean]
    simpa [arc] using he

private theorem free (t : ℝ) (x : State) : sqSize (step 1 t x) = sqSize x := by
  unfold step turn sqSize sizeSq
  simp only [one_mul,div_one]
  calc
    _ = (x.1^2 + x.2^2) * (sin t ^ 2 + cos t ^ 2) := by ring
    _ = _ := by rw [sin_sq_add_cos_sq,mul_one]

private theorem soft (x : State) : step (1/2) π x = (2*x.2,-x.1/2) := by
  simp only [step,turn,show 1/2*π = π/2 by ring,cos_pi_div_two,sin_pi_div_two]
  congr 1 <;> ring

private theorem stiff (x : State) : step 2 (π/4) x = (x.2/2,-2*x.1) := by
  simp only [step,turn,show 2*(π/4) = π/2 by ring,cos_pi_div_two,sin_pi_div_two]
  congr 1 <;> ring

private def expand (D : ℝ) (x : State) :=
  if x.1^2 ≤ x.2^2 then pulse (1/2) π 2 (π/4) D x
  else pulse 2 (π/4) (1/2) π D x

private theorem expand_full (hD : 2*π ≤ D) (x : State) : Full D x (expand D x) := by
  unfold expand
  split
  · exact full_pulse (by norm_num) (by norm_num) (by norm_num [Admissible])
      (by norm_num [Admissible]) Real.pi_pos.le (by positivity)
      (by linarith only [Real.pi_pos,hD]) (by norm_num) (by ring) x
  · exact full_pulse (by norm_num) (by norm_num) (by norm_num [Admissible])
      (by norm_num [Admissible]) (by positivity) Real.pi_pos.le
      (by linarith only [Real.pi_pos,hD]) (by norm_num) (by ring) x

private theorem expand_gain (D : ℝ) (x : State) :
    8 * sqSize x ≤ sqSize (expand D x) := by
  unfold expand
  split
  · rename_i h
    rw [pulse,free,soft,stiff]
    simp only [sqSize,sizeSq]
    linarith only [h,sq_nonneg x.1]
  · rename_i h
    rw [pulse,free,stiff,soft]
    simp only [sqSize,sizeSq]
    linarith only [lt_of_not_ge h,sq_nonneg x.2]

private def states (D : ℕ → ℝ) : ℕ → State
  | 0 => (1,0)
  | i+1 => expand (D i) (states D i)

private theorem states_gain (D : ℕ → ℝ) (n : ℕ) : (8:ℝ)^n ≤ sqSize (states D n) := by
  induction n with
  | zero => norm_num [states,sqSize,sizeSq]
  | succ n ih =>
    rw [pow_succ',states]
    exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans (expand_gain _ _)

/-- For any prescribed list of heavy durations there is a single
trajectory attaining geometric growth through all the generations. -/
theorem growing_run {q : ℕ → ℝ} {n : ℕ} (h : ∀ i < n, 1 ≤ q i) :
    ∃ z : ℕ → State, Run (fun i => length (q i)) z n ∧
      sqSize (z 0) = 1 ∧ (8:ℝ)^n ≤ sqSize (z n) := by
  let D := fun i => length (q i)
  refine ⟨states D, ?_, by norm_num [states,sqSize,sizeSq], states_gain D n⟩
  intro i hi
  left
  rw [states]
  exact expand_full (le_mul_of_one_le_right (by positivity : 0 ≤ 2*π) (h i hi)) _

end Kirchhoff.Sharp.ScalarPulse

#print axioms Kirchhoff.Sharp.ScalarPulse.growing_run
