module

public import Kirchhoff.Sharp.AsymptoticEndpoint

@[expose] public section

/-!
# A peak at half the critical exponent

The harmonic mean in the correction kernel is bounded by the
geometric mean. Thus the same finite correction gives a lower bound
for peaks of the half-frequency moment. This argument uses the
full critical limit, without a small-energy assumption.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary Finset
open scoped Topology

variable {T t d : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ} {X : Flow}

namespace Quartic

theorem half_mul {x : ℝ} (hx : 0 < x) :
    (x^(1/2:ℝ)) ^ (2:ℕ) = x := by
  rw [sq, ← Real.rpow_add hx, show (1:ℝ)/2+1/2 = 1 by norm_num,Real.rpow_one]

theorem kernel_half (n m : ℕ) :
    2 * kernel n m ≤ freq n ^ (1/2:ℝ) * freq m ^ (1/2:ℝ) := by
  have hn := freq_pos n
  have hm := freq_pos m
  have hp := sq_nonneg (freq n ^ (1/2:ℝ) - freq m ^ (1/2:ℝ))
  rw [sub_sq,half_mul hn,half_mul hm] at hp
  let y := freq n ^ (1/2:ℝ) * freq m ^ (1/2:ℝ)
  have hy : y^2 = freq n * freq m := by
    unfold y
    rw [mul_pow,half_mul hn,half_mul hm]
  have hh : 2*y ≤ freq n + freq m := by unfold y; linarith only [hp]
  rw [kernel, ← mul_div_assoc,div_le_iff₀ (add_pos hn hm),← hy]
  change 2*y^2 ≤ y * (freq n + freq m)
  have hY : 0 ≤ y := by unfold y; positivity
  exact (show 2*y^2 = y*(2*y) by ring).trans_le (mul_le_mul_of_nonneg_left hh hY)

theorem half_sum (hu : SmoothSolution u T u₀ u₁) (ht : t ∈ Ico 0 T) :
    HasSum (fun n => freq n ^ (1/2:ℝ) * (Flow.physical T u).e n t) (Z (1/8) u t) := by
  simpa only [show (4:ℝ)*(1/8) = 1/2 by norm_num] using smooth_Z_sum hu ht (1/8)

theorem pair_half (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (ht : t ∈ Ico 0 T)
    (F : Finset ℕ) :
    let X := Flow.physical T u
    2 * bilinear pairAction X F t ≤ (√X.C * Z (1/8) u t)^2 := by
  let X := Flow.physical T u
  have h : X.Valid T := valid hu hT
  let f := fun n => freq n ^ (1/2:ℝ) * X.D n t
  have hf (n : ℕ) : 0 ≤ f n :=
    mul_nonneg (Real.rpow_pos_of_pos (freq_pos n) _).le (action_nonneg h ht n)
  have hm := (half_sum hu ht).mul_left √X.C
  have h₁ : (∑ n ∈ F, f n) ≤ √X.C * Z (1/8) u t := by
    have hg (n : ℕ) : f n ≤ √X.C * (freq n^(1/2:ℝ) * X.e n t) := by
      unfold f
      rw [mul_left_comm (√X.C)]
      exact mul_le_mul_of_nonneg_left (h.D_comparison n ht).2
        (Real.rpow_pos_of_pos (freq_pos n) _).le
    exact (sum_le_sum (s := F) (fun n _ => hg n)).trans
      ((hm.summable.sum_le_tsum F (fun n _ => (hf n).trans (hg n))).trans_eq hm.tsum_eq)
  refine le_trans ?_ (pow_le_pow_left₀ (sum_nonneg fun n _ => hf n) h₁ 2)
  rw [bilinear,Finset.mul_sum,sq,Finset.sum_mul]
  refine sum_le_sum fun n _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine sum_le_sum fun m _ => ?_
  have hnm := mul_le_mul_of_nonneg_right (kernel_half n m)
    (mul_nonneg (action_nonneg h ht n) (action_nonneg h ht m))
  unfold pairAction f
  linarith only [hnm]

theorem damp_half (h : X.Valid T) (ht : t ∈ Ico 0 T)
    (F : Finset ℕ) (hd : 0 < d) (hd' : d ≤ 1)
    (hz : |linear b X F t - X.z t| ≤ 1/8)
    (hk : 2 * d * bilinear pairAction X F t ≤ 1)
    (hy : 4 ≤ d * linear Flow.D X F t) :
    linear Flow.D X F t / 2 ≤ modified X F t ∧ modified X F t ≤ 2 * linear Flow.D X F t ∧
    d * slope X F t ≤ modified X F t := by
  let Y := linear Flow.D X F t
  let K := bilinear pairAction X F t
  have hY : 1 ≤ Y := by
    have hnn := linear_nonneg h ht F
    linarith only [hy,mul_le_mul_of_nonneg_right hd' hnn]
  have hK : K ≤ Y/8 := by
    apply (mul_le_mul_iff_of_pos_left hd).mp
    unfold K Y
    linarith only [hk,hy]
  have hQ := abs_le.mp ((bilinear_bound F (abs_correction h ht)).trans hK)
  have hlow : Y / 2 ≤ modified X F t := by
    change Y / 2 ≤ Y - bilinear correction X F t
    linarith only [hQ.2,hY]
  refine ⟨hlow,?_,?_⟩
  · change Y - bilinear correction X F t ≤ 2 * Y
    linarith only [hQ.1,hY]
  have hspeed : |X.z t| ≤ 5/4*Y := by
    have hb := abs_le.mp (linear_bound F (abs_b h ht))
    have he := abs_le.mp hz
    change 1 ≤ linear Flow.D X F t at hY
    unfold Y
    rw [abs_le]
    constructor <;> linarith only [hb.1,hb.2,he.1,he.2,hY]
  have hq : |(linear b X F t - X.z t)/(2*X.c t)| ≤ 1/8 := by
    rw [abs_div,abs_of_pos (mul_pos (by norm_num : (0:ℝ) < 2) (h.c_pos ht))]
    exact (div_le_self (abs_nonneg _) (by linarith only [h.lower t ht])).trans hz
  have hR : |bilinear remainder X F t| ≤ K := bilinear_bound F (abs_remainder h ht)
  have hderiv : slope X F t ≤ (1/8)*Y + (5/4*Y)*K := by
    refine (le_abs_self _).trans ?_
    rw [slope]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    exact add_le_add
      (mul_le_mul hq (linear_bound F (abs_a h ht)) (abs_nonneg _) (by norm_num))
      (mul_le_mul hspeed hR (abs_nonneg _) (by positivity))
  have hnn : 0 ≤ Y := zero_le_one.trans hY
  refine (mul_le_mul_of_nonneg_left hderiv hd.le).trans ?_
  change 2*d*K ≤ 1 at hk
  change _ ≤ Y - bilinear correction X F t
  linarith only [mul_le_mul_of_nonneg_right hd' hnn,
    mul_le_mul_of_nonneg_right hk hnn,hQ.2,hY]

#print axioms pair_half
#print axioms damp_half

end Quartic
end Kirchhoff.Sharp
