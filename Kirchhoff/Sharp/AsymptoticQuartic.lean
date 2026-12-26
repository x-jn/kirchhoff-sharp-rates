module

public import Kirchhoff.Sharp.AsymptoticOscillators

@[expose] public section

/-!
# A finite modified energy at the first spectral moment

All differentiations are on finite sets. The uncancelled quadratic
term has the difference between the full coefficient derivative and
the derivative contributed by the retained modes as a factor.
-/

noncomputable section
namespace Kirchhoff.Sharp.Quartic

open Real Set Filter Finset Necessary
open scoped Topology

variable {X : Flow} {T t δ : ℝ}

def linear (v : Flow → ℕ → ℝ → ℝ) (X : Flow) (F : Finset ℕ) (t : ℝ) :=
  ∑ n ∈ F, freq n * v X n t

def bilinear (q : Flow → ℕ → ℕ → ℝ → ℝ) (X : Flow) (F : Finset ℕ) (t : ℝ) :=
  ∑ n ∈ F, ∑ m ∈ F, kernel n m * q X n m t

def pairAction (X : Flow) (n m : ℕ) (t : ℝ) := X.D n t * X.D m t

def modified (X : Flow) (F : Finset ℕ) (t : ℝ) :=
  linear Flow.D X F t - bilinear correction X F t

def slope (X : Flow) (F : Finset ℕ) (t : ℝ) :=
  (linear b X F t - X.z t) / (2 * X.c t) * linear a X F t +
    X.z t * bilinear remainder X F t

theorem linear_deriv (h : X.Valid T) (ht : t ∈ Ico 0 T) (F : Finset ℕ) :
    HasDerivWithinAt (linear Flow.D X F)
      (-(X.z t/(2*X.c t)) * linear a X F t) (Ici 0) t := by
  apply (HasDerivWithinAt.fun_sum (u := F)
    (fun n _ => (h.D_deriv n ht).const_mul (freq n))).congr_deriv
  rw [linear,Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [a,Flow.b]
  have hc := h.c_pos ht
  field_simp

theorem bilinear_deriv (h : X.Valid T) (ht : t ∈ Ico 0 T) (F : Finset ℕ) :
    HasDerivWithinAt (bilinear correction X F)
      (-(1/(4*X.c t)) * (linear b X F t * linear a X F t +
        linear a X F t * linear b X F t) -
          X.z t * bilinear remainder X F t) (Ici 0) t := by
  apply (HasDerivWithinAt.fun_sum (u := F) (fun n _ =>
    HasDerivWithinAt.fun_sum (u := F) (fun m _ => pair_deriv h ht n m))).congr_deriv
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.sum_mul, linear, bilinear]

theorem modified_deriv (h : X.Valid T) (ht : t ∈ Ico 0 T) (F : Finset ℕ) :
    HasDerivWithinAt (modified X F) (slope X F t) (Ici 0) t := by
  apply ((linear_deriv h ht F).fun_sub (bilinear_deriv h ht F)).congr_deriv
  rw [slope]
  ring

theorem kernel_nonneg (n m : ℕ) : 0 ≤ kernel n m :=
  (div_pos (mul_pos (freq_pos _) (freq_pos _)) (add_pos (freq_pos _) (freq_pos _))).le

theorem kernel_left (n m : ℕ) : kernel n m ≤ freq n := by
  rw [kernel,div_le_iff₀ (add_pos (freq_pos n) (freq_pos m))]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (freq_pos _).le) (freq_pos _).le

theorem kernel_right (n m : ℕ) : kernel n m ≤ freq m := by
  rw [show kernel n m = kernel m n by unfold kernel; rw [mul_comm, add_comm]]
  exact kernel_left m n

theorem linear_nonneg (h : X.Valid T) (ht : t ∈ Ico 0 T) (F : Finset ℕ) :
    0 ≤ linear Flow.D X F t :=
  sum_nonneg fun n _ => mul_nonneg (freq_pos _).le (action_nonneg h ht n)

theorem linear_bound {v : Flow → ℕ → ℝ → ℝ} (F : Finset ℕ)
    (hv : ∀ n, |v X n t| ≤ X.D n t) :
    |linear v X F t| ≤ linear Flow.D X F t := by
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun n _ => ?_)
  rw [abs_mul,abs_of_pos (freq_pos n)]
  exact mul_le_mul_of_nonneg_left (hv n) (freq_pos n).le

theorem bilinear_bound {q : Flow → ℕ → ℕ → ℝ → ℝ} (F : Finset ℕ)
    (hq : ∀ n m, |q X n m t| ≤ X.D n t * X.D m t) :
    |bilinear q X F t| ≤ bilinear pairAction X F t := by
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun n _ => ?_)
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun m _ => ?_)
  rw [abs_mul,abs_of_nonneg (kernel_nonneg n m)]
  exact mul_le_mul_of_nonneg_left (hq n m) (kernel_nonneg n m)

theorem modified_bounds (h : X.Valid T) (ht : t ∈ Ico 0 T) (F : Finset ℕ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (hY : 1 ≤ linear Flow.D X F t)
    (hK : bilinear pairAction X F t ≤ δ * linear Flow.D X F t)
    (hz : |linear b X F t - X.z t| ≤ δ) :
    linear Flow.D X F t / 2 ≤ modified X F t ∧
    modified X F t ≤ 2 * linear Flow.D X F t ∧
    |slope X F t| ≤ 12 * δ * modified X F t ^ 2 := by
  let Y := linear Flow.D X F t
  have hy : 0 ≤ Y := linear_nonneg h ht F
  have hQ := (bilinear_bound F (abs_correction h ht)).trans hK
  have hQ' := abs_le.mp (hQ.trans (mul_le_mul_of_nonneg_right hδ' hy))
  have h₁ : Y / 2 ≤ modified X F t := by
    rw [modified]
    unfold Y
    linarith only [hQ'.2]
  refine ⟨h₁,?_,?_⟩
  · rw [modified]
    linarith only [hQ'.1,hY]
  have hR := (bilinear_bound F (abs_remainder h ht)).trans hK
  have hz' : |X.z t| ≤ 2*Y := by
    have ha := abs_le.mp (linear_bound F (abs_b h ht))
    have hb := abs_le.mp hz
    unfold Y
    rw [abs_le]
    constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,hδ',hY]
  have hd : |(linear b X F t - X.z t)/(2*X.c t)| ≤ δ := by
    rw [abs_div,abs_of_pos (mul_pos (by norm_num : (0:ℝ) < 2) (h.c_pos ht))]
    exact (div_le_self (abs_nonneg _) (by linarith only [h.lower t ht])).trans hz
  rw [slope]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  apply (add_le_add (mul_le_mul hd (linear_bound F (abs_a h ht)) (abs_nonneg _) hδ.le)
    (mul_le_mul hz' hR (abs_nonneg _) (by positivity))).trans
  have h₂ : Y ≤ Y^2 := le_self_pow₀ hY (by norm_num)
  have h₃ := pow_le_pow_left₀ (by positivity : 0 ≤ Y / 2) h₁ 2
  change δ * Y + 2 * Y * (δ * Y) ≤ _
  linarith only [mul_le_mul_of_nonneg_left h₂ hδ.le, mul_le_mul_of_nonneg_left h₃ hδ.le]

#print axioms modified_deriv
#print axioms modified_bounds

end Kirchhoff.Sharp.Quartic
