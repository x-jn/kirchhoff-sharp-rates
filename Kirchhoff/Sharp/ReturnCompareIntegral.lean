module

public import Kirchhoff.Gevrey.MeanTransfer

@[expose] public section

/-!
# Stability of the integral of a measured coefficient

The bound only uses the overlap of the observation intervals and the
unmatched duration. It also applies when either duration is zero.
-/

noncomputable section
namespace Kirchhoff.Gevrey.ReturnCompare

open Set MeanTransfer

variable {u v : Segment} {e M T : ℝ}

private theorem ordered_integral (hu : Segment.Bounded M u) (hv : Segment.Bounded M v)
    (ht : u.T ≤ v.T) (hT : u.T ≤ T) (hc : Segment.Close u v e) :
    |u.T*u.mean - v.T*v.mean| ≤ (T+M)*e := by
  have he := (abs_nonneg _).trans hc.duration
  have he' := hc.coeff
  rw [min_eq_left ht] at he'
  have h₁ : |(∫ t in 0..u.T, u.c t) - ∫ t in 0..u.T, v.c t| ≤ T*e := by
    rw [← intervalIntegral.integral_sub (hu.continuous.intervalIntegrable _ _)
      (hv.continuous.intervalIntegrable _ _)]
    apply (Segment.integral_bound (f := fun t => u.c t - v.c t) hu.time he').trans
    rw [sub_zero,mul_comm]
    exact mul_le_mul_of_nonneg_right hT he
  have h₂ : |∫ t in u.T..v.T, v.c t| ≤ M*e := by
    apply (Segment.integral_bound (f := v.c) ht
      (fun t hh => hv.bound t ⟨hu.time.trans hh.1,hh.2⟩)).trans
    exact mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans ((abs_sub_comm ..).le.trans hc.duration)) hv.M_nonneg
  have h := intervalIntegral.integral_add_adjacent_intervals
    (hv.continuous.intervalIntegrable 0 u.T (μ := MeasureTheory.volume))
    (hv.continuous.intervalIntegrable u.T v.T)
  rw [u.duration_mul_mean,v.duration_mul_mean,← h,← sub_sub,add_mul]
  exact (abs_sub ..).trans (add_le_add h₁ h₂)

theorem integral_le (hu : Segment.Bounded M u) (hv : Segment.Bounded M v)
    (huT : u.T ≤ T) (hvT : v.T ≤ T) (hc : Segment.Close u v e) :
    |u.T*u.mean - v.T*v.mean| ≤ (T+M)*e := by
  rcases le_total u.T v.T with ht | ht
  · exact ordered_integral hu hv ht huT hc
  · rw [abs_sub_comm]
    apply ordered_integral hv hu ht hvT
    refine ⟨(abs_sub_comm ..).le.trans hc.duration,?_⟩
    rw [min_comm]
    exact fun t h => (abs_sub_comm ..).le.trans (hc.coeff t h)

#print axioms integral_le

end Kirchhoff.Gevrey.ReturnCompare
