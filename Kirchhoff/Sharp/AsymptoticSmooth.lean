module

public import Kirchhoff.Gevrey.Necessary
public import Kirchhoff.PDE.Power

@[expose] public section

/-!
# Smooth Dirichlet solutions belong to every spectral power domain

The equation with the stiffness of the original solution is linear in
the spatial derivatives. At each stage the equation extends to the two
ends by continuity. The fixed boundary values then force the next even
spatial derivative to vanish there. This verifies the compatibility
conditions instead of assuming rapid decay of the initial spectrum.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter MeasureTheory Necessary Strip
open scoped Topology ContDiff

variable {T t x : ℝ} {u v : ℝ → ℝ → ℝ} {u₀ u₁ c : ℝ → ℝ}

private abbrev Smooth (T : ℝ) (v : ℝ → ℝ → ℝ) :=
  ContDiffOn ℝ ∞ (Function.uncurry v) (rect T)

private abbrev Wave (T : ℝ) (c : ℝ → ℝ) (v : ℝ → ℝ → ℝ) :=
  ∀ t ∈ Ico 0 T, ∀ x ∈ Ioo 0 π, acceleration v t x = c t * dx T (dx T v) t x

private abbrev FixedEnds (T : ℝ) (v : ℝ → ℝ → ℝ) :=
  ∀ t ∈ Ico 0 T, v t 0 = 0 ∧ v t π = 0

private theorem fixed_velocity (hb : FixedEnds T v) : FixedEnds T (velocity v) := by
  intro t ht
  have h (x : ℝ) (he : ∀ r ∈ Ico 0 T, v r x = 0) : velocity v t x = 0 := by
    have hd : HasDerivWithinAt (fun r => v r x) 0 (Ico 0 T) t :=
      (hasDerivWithinAt_const t _ (0 : ℝ)).congr_of_mem he ht
    exact (hd.mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds ht.2))).derivWithin
        (uniqueDiffOn_Ici 0 t ht.1)
  exact ⟨h _ fun _ hr => (hb _ hr).1, h _ fun _ hr => (hb _ hr).2⟩

private theorem fixed_second (hv : Smooth T v) (he : Wave T c v) (hb : FixedEnds T v)
    (hc : ∀ t ∈ Ico 0 T, c t ≠ 0) : FixedEnds T (dx T (dx T v)) := by
  intro t ht
  have hi : EqOn (acceleration v t) (fun x => c t * dx T (dx T v) t x) (Ioo 0 π) :=
    fun x hx => he t ht x hx
  have h₁ := smooth_velocity (smooth_velocity hv)
  have h₂ := smooth_diff (smooth_diff hv (0,1)) (0,1)
  have hj := hi.of_subset_closure (continuousOn_spaceSlice h₁.continuousOn ht)
    (continuousOn_const.mul (continuousOn_spaceSlice h₂.continuousOn ht))
    Ioo_subset_Icc_self (by rw [closure_Ioo pi_pos.ne])
  have ha := fixed_velocity (fixed_velocity hb) t ht
  have h (x : ℝ) (hx : x ∈ Icc 0 π) (hz : acceleration v t x = 0) :
      dx T (dx T v) t x = 0 :=
    (mul_eq_zero.mp ((hj hx).symm.trans hz)).resolve_left (hc t ht)
  exact ⟨h 0 ⟨le_rfl,pi_pos.le⟩ ha.1, h π ⟨pi_pos.le,le_rfl⟩ ha.2⟩

private theorem velocity_dx (hv : Smooth T v) (ht : t ∈ Ico 0 T) (hx : x ∈ Icc 0 π) :
    velocity (dx T v) t x = dx T (velocity v) t x :=
  (hasDerivWithinAt_dx_time hv ht hx).derivWithin (uniqueDiffOn_Ici 0 t ht.1)

private theorem wave_dx (hv : Smooth T v) (he : Wave T c v) :
    Wave T c (dx T v) := by
  intro t ht x hx
  have hx' := Ioo_subset_Icc_self hx
  have ht' : (fun r => velocity (dx T v) r x) =ᶠ[𝓝[Ici 0] t]
      (fun r => dx T (velocity v) r x) := by
    filter_upwards [inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds ht.2)] with r hr
    exact velocity_dx hv hr hx'
  have hxg : acceleration v t =ᶠ[𝓝 x] (fun y => c t * dx T (dx T v) t y) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact he t ht y hy
  calc
    acceleration (dx T v) t x = velocity (dx T (velocity v)) t x :=
      ht'.derivWithin_eq_of_mem ht.1
    _ = dx T (acceleration v) t x := velocity_dx (smooth_velocity hv) ht hx'
    _ = _ := (hasDerivAt_space (smooth_velocity (smooth_velocity hv)) ht hx).unique
      (((hasDerivAt_space (smooth_diff (smooth_diff hv (0,1)) (0,1)) ht hx).const_mul
        (c t)).congr_of_eventuallyEq hxg)

private theorem velocity_second (hv : Smooth T v) (ht : t ∈ Ico 0 T) (hx : x ∈ Ioo 0 π) :
    velocity (dx T (dx T v)) t x = dx T (dx T (velocity v)) t x := by
  rw [velocity_dx (smooth_diff hv (0,1)) ht (Ioo_subset_Icc_self hx)]
  have he : velocity (dx T v) t =ᶠ[𝓝 x] dx T (velocity v) t := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact velocity_dx hv ht (Ioo_subset_Icc_self hy)
  exact (hasDerivAt_space (smooth_velocity (smooth_diff hv (0,1))) ht hx).unique
    ((hasDerivAt_space (smooth_diff (smooth_velocity hv) (0,1)) ht hx).congr_of_eventuallyEq he)

private theorem coeff_second (hv : Smooth T v) (hb : FixedEnds T v)
    (ht : t ∈ Ico 0 T) {g : ℝ → ℝ} (hg : EqOn g (dx T (dx T v) t) (Ioo 0 π)) (n : ℕ) :
    coeff g n = -(freq n ^ 2 * coeff (v t) n) := by
  have hs : ContDiffOn ℝ 2 (v t) (Icc 0 π) :=
    (hv.comp (f := fun x => (t, x)) (contDiffOn_const.prodMk contDiffOn_id)
      (fun _ hx => ⟨ht, hx⟩)).of_le (by simp)
  rw [← coeff_laplacian hs (hb _ ht).1 (hb _ ht).2 n, coeff, coeff, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  rw [hg hx, laplacian_eq_neg_dx_dx hv ht hx, neg_mul, neg_neg]

private theorem domain_succ {f g : ℝ → ℝ} {k : ℕ} (hf : ContinuousOn f (Icc 0 π))
    (hg : InDomain (k:ℝ) g) (he : ∀ n, coeff g n = -(freq n ^ 2 * coeff f n)) :
    InDomain ((k+1:ℕ):ℝ) f := by
  refine ⟨Dirichlet.memLp_of_continuousOn hf, hg.2.congr fun n => ?_⟩
  rw [mode, mode, he, Nat.cast_succ, mul_add, mul_one,
    Real.rpow_add (freq_pos n), Real.rpow_two]
  ring

private theorem domain_nat (hv : Smooth T v) (he : Wave T c v) (hb : FixedEnds T v)
    (hc : ∀ t ∈ Ico 0 T, c t ≠ 0) (ht : t ∈ Ico 0 T) (k : ℕ) :
    InDomain (k:ℝ) (v t) ∧ InDomain (k:ℝ) (velocity v t) := by
  induction k generalizing v with
  | zero =>
    have h {f : ℝ → ℝ → ℝ} (hf : Smooth T f) : InDomain 0 (f t) := by
      have hi := Dirichlet.memLp_of_continuousOn (continuousOn_spaceSlice hf.continuousOn ht)
      exact ⟨hi, by simpa only [mode_zero] using summable_sq_coeff hi⟩
    rw [Nat.cast_zero]
    exact ⟨h hv, h (smooth_velocity hv)⟩
  | succ k ih =>
    obtain ⟨hf,hg⟩ := ih (smooth_diff (smooth_diff hv (0,1)) (0,1))
      (wave_dx (smooth_diff hv (0,1)) (wave_dx hv he)) (fixed_second hv he hb hc)
    exact ⟨domain_succ (continuousOn_spaceSlice hv.continuousOn ht) hf
        (coeff_second hv hb ht (fun _ _ => rfl)),
      domain_succ (continuousOn_spaceSlice (smooth_velocity hv).continuousOn ht) hg
        (coeff_second (smooth_velocity hv) (fixed_velocity hb) ht
          (fun _ hx => velocity_second hv ht hx))⟩

/-- No separate assumption on the smooth state's spectral domains is required. -/
theorem smooth_domains (hu : SmoothSolution u T u₀ u₁) (ht : t ∈ Ico 0 T) (s : ℝ) :
    InDomain s (u t) ∧ InDomain s (velocity u t) := by
  obtain ⟨k,hk⟩ := exists_nat_ge s
  have he : Wave T (Comparison.stiffness T u) u :=
    fun _ ht _ hx => Comparison.acceleration_eq hu ht hx
  have hc (r : ℝ) (_ : r ∈ Ico 0 T) : Comparison.stiffness T u r ≠ 0 :=
    (zero_lt_one.trans_le (Comparison.stiffness_ge_one T u r)).ne'
  obtain ⟨hf,hg⟩ := domain_nat hu.smooth he hu.boundary hc ht k
  exact ⟨hf.of_le hk, hg.of_le hk⟩

theorem smooth_moment (hu : SmoothSolution u T u₀ u₁) (ht : t ∈ Ico 0 T) (s : ℝ) :
    Summable (fun n => freq n ^ s * (Flow.physical T u).e n t) := by
  have h := summable_weightedEnergy (smooth_domains hu ht (1/2+s/4)).1
    (smooth_domains hu ht (s/4)).2
  rw [show 4 * (s/4) = s by ring] at h
  refine h.congr fun n => ?_
  change _ = freq n ^ s * (coeff (velocity u t) n ^ 2 + freq n ^ 2 * coeff (u t) n ^ 2)
  rw [mul_pow, add_comm]

theorem any_moment (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (m : ℕ) :
    Summable (fun n => freq n ^ m * (Flow.physical T u).e n 0) := by
  simpa only [Real.rpow_natCast] using smooth_moment hu ⟨le_rfl,hT⟩ (m:ℝ)

#print axioms smooth_domains
#print axioms smooth_moment
#print axioms any_moment

end Kirchhoff.Sharp
