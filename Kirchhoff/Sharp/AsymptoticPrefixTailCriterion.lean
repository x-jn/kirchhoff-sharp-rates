module

public import Kirchhoff.Sharp.AsymptoticPrefixTailFinite
public import Kirchhoff.Sharp.WeakTraceCriterion

@[expose] public section

noncomputable section

/-!
# Choosing the two cutoffs

Tightness fixes a common threshold for the first cutoff on a late
interval. For each first cutoff and each compact subinterval, one
second cutoff controls the final error uniformly in time.
-/

namespace Kirchhoff.Sharp.Prefix.Tail

open Real Set Filter Finset Necessary
open scoped Topology

variable {X : Flow} {T t : ℝ} {i j N L : ℕ}

variable {U r : ℝ}

def missing (X : Flow) (N : ℕ) (t : ℝ) :=
  X.E - (X.c t - 1)^2/2 - ∑ n ∈ range N, X.e n t

theorem missing_ge (h : X.Valid T) (ht : t ∈ Ico 0 T) (hk : Control X t U) (N : ℕ) :
    gap X N t ≤ missing X N t := by
  have he := (h.energy t ht).sub hk.strain
  have hi := (he.summable.sum_le_tsum (range N) fun n _ =>
    sub_nonneg.mpr (s_le X n t)).trans_eq he.tsum_eq
  change (∑ n ∈ range N, (X.e n t-s X n t)) ≤ X.E-(X.c t-1)^2/2-(X.c t-1) at hi
  rw [sum_sub_distrib] at hi
  change X.c t-(1+∑ n ∈ range N, s X n t) ≤ _
  unfold missing
  linarith only [hi]

theorem H_missing (h : X.Valid T) (ht : t ∈ Ico 0 T) (hk : Control X t U) (N : ℕ) :
    H X N t ≤ (1+X.C) * missing X N t := by
  have hg := hk.gap_nonneg N
  have hh : (X.c t - 1) + (c X N t - 1) ≤ 2*X.C := by
    linarith only [hk.c_le N,h.upper t ht]
  have h₁ := mul_le_mul_of_nonneg_right hh hg
  have h₂ := mul_le_mul_of_nonneg_left (missing_ge h ht hk N)
    (zero_le_one.trans h.C_ge)
  rw [H_eq]
  unfold gap at h₁ h₂
  unfold missing at h₂ ⊢
  linarith only [h₁,h₂]

theorem H_bound (h : X.Valid T) (ht : t ∈ Ico 0 T) (hk : Control X t U) (N : ℕ) :
    w N * H X N t ≤ (1+X.C) * X.M2 t := by
  let f (n : ℕ) := if n ∈ range N then X.e n t else 0
  have hf : HasSum f (∑ n ∈ range N, X.e n t) := by
    rw [show (∑ n ∈ range N, X.e n t) = ∑ n ∈ range N, f n from
      sum_congr rfl (fun _ hn => (ite_eq_left hn).symm)]
    exact hasSum_sum_of_ne_finset_zero fun _ hn => ite_eq_right hn
  have hh : w N * missing X N t ≤ U := by
    refine hasSum_le (fun n => ?_) (((h.energy t ht).sub hf).mul_left (w N)) hk.weighted
    change w N * (X.e n t-f n) ≤ w n * X.e n t
    by_cases hn : n ∈ range N
    · rw [show f n = X.e n t from ite_eq_left hn,sub_self,mul_zero]
      exact mul_nonneg (w_pos n).le (X.e_nonneg n t)
    rw [show f n = 0 from ite_eq_right hn,sub_zero]
    exact mul_le_mul_of_nonneg_right (w_mono (not_lt.mp (mt mem_range.mpr hn)))
      (X.e_nonneg n t)
  apply (mul_le_mul_of_nonneg_left (H_missing h ht hk N) (w_pos _).le).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hh.trans (hk.le_mass h ht))
    (add_nonneg zero_le_one (zero_le_one.trans h.C_ge))

theorem first_cut (h : X.Valid T) (hD : ∀ D > 0, TailEnergyBound X T D) :
    ∃ N₀ : ℕ, ∀ᶠ t in 𝓝[<] T, ∀ U, Control X t U → ∀ N ≥ N₀,
      12 * √X.C * H X N t ≤ 1 := by
  have hc := zero_lt_one.trans_le h.C_ge
  let D := 1/(12*√X.C*(1+X.C))
  have hd : 0 < D := by unfold D; positivity
  obtain ⟨F,hF⟩ := hD D hd
  obtain ⟨N₀,h₀⟩ := F.exists_nat_subset_range
  refine ⟨N₀,?_⟩
  filter_upwards [hF,Ico_mem_nhdsLT h.positive] with t ht' ht U hk N hn
  have hle := sum_le_sum_of_subset_of_nonneg (h₀.trans (range_mono hn))
    (fun i _ _ => X.e_nonneg i t)
  have hh : missing X N t ≤ D := (sub_le_sub_left hle _).trans ht'
  have hi := (H_missing h ht hk N).trans (mul_le_mul_of_nonneg_left hh (by positivity))
  apply (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 12 * √X.C)).trans
  unfold D
  exact le_of_eq (by field_simp)

theorem second_cut (h : X.Valid T) (hs : Truncation.Compatible X T)
    (hr : 0 ≤ r) (ht : t < T) (N : ℕ) :
    ∃ L ≥ N, ∀ v ∈ Icc r t, ∀ U, Control X v U →
      3 * freq N * moment X N v * H X L v ≤ 1 := by
  have hsub : Icc r t ⊆ Ico 0 T := fun _ hv => ⟨hr.trans hv.1,hv.2.trans_lt ht⟩
  obtain ⟨R,hR⟩ := isCompact_Icc.bddAbove_image (h.cont.mono hsub)
  let B := 3 * freq N * R * ((1+X.C)*R)
  obtain ⟨n,hn⟩ := exists_nat_gt (B^2)
  have hw : B ≤ w n := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (w_pos n).le
    rw [w_sq]
    exact hn.le.trans (le_add_of_nonneg_right zero_le_one)
  let L := max N n
  refine ⟨L,le_max_left ..,?_⟩
  intro v hv U hk
  have hv' := hsub hv
  have hm : X.M2 v ≤ R := hR (mem_image_of_mem _ hv)
  have h₁ := (hk.moment_le N).trans ((hk.le_mass h hv').trans hm)
  have hc := zero_lt_one.trans_le h.C_ge
  have h₂ := (H_bound h hv' hk L).trans (mul_le_mul_of_nonneg_left hm (by positivity))
  have hp := freq_pos N
  have h₀ := (h.nonneg hv').trans hm
  have h₃ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 3*freq N)
  apply (mul_le_mul_iff_of_pos_left (w_pos L)).mp
  rw [mul_one,mul_left_comm]
  have h₆ := (bounds h hs hv').nonneg L
  exact (mul_le_mul h₃ h₂ (mul_nonneg (w_pos _).le h₆) (by positivity)).trans
    (hw.trans (w_mono (le_max_right ..)))

#print axioms first_cut
#print axioms second_cut

end Kirchhoff.Sharp.Prefix.Tail

/-!
## The capped moment at a full-energy trace

The cost at any fixed cutoff is a function of finitely many
coordinates and the conserved energy. The terminal eighth-power
condition bounds the limits of all these costs at once.
-/

namespace Kirchhoff.Sharp

open Real Set Filter Finset Necessary Escape
open scoped Topology

variable {T E : ℝ} {p q : ℕ → ℝ} {u : ℝ → ℝ → ℝ}

/-- Finiteness of the half-frequency moment of the terminal energy. -/
def EighthMoment (p q : ℕ → ℝ) : Prop :=
  Summable (fun n => √(freq n) * (p n^2 + q n^2))

theorem Critical.eighth (h : Critical p q) : EighthMoment p q := by
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ h
  intro n
  have hw := (le_mul_of_one_le_right (Prefix.w_pos n).le (Prefix.w_ge n)).trans_eq
    (Prefix.w_mul n)
  exact mul_le_mul_of_nonneg_right hw (by positivity)

namespace Prefix.Tail

def charge (N : ℕ) (E : ℝ) (p q : ℕ → ℝ) :=
  (∑ n ∈ range N, w n * (p n^2 + q n^2)) + w N * Truncation.H N E p q

theorem charge_eq (X : Flow) (N : ℕ) (t : ℝ) :
    Y X N t = charge N X.E (Truncation.x X t) (Truncation.v X t) := by
  unfold Y charge H moment
  congr 1
  exact sum_congr rfl fun i _ => by rw [e_eq,s,Truncation.v,add_comm (X.p i t ^ 2)]

theorem charge_bound (hp : Summable (fun n => p n^2)) (hq : Summable (fun n => q n^2))
    (hE : 0 < E) (he : phaseEnergy 1 p q = E) (hc : EighthMoment p q) (N : ℕ) :
    charge N E p q ≤ (2+E) * ∑' n, w n * (p n^2 + q n^2) := by
  let F := range N
  let f (n : ℕ) := w n * (p n^2 + q n^2)
  have hf : Summable f := hc
  have h₀ : 0 ≤ ∑ n ∈ F, f n := sum_nonneg fun n _ => mul_nonneg (w_pos _).le (by positivity)
  have hl := le_mul_of_one_le_left h₀ (by linarith only [hE] : 1 ≤ 2+E)
  have hH : Truncation.H N E p q ≤ (2+E) * tailMass p q F := by
    have hh := (cut_estimate one_pos hp hq F).2
    rw [he,div_one,one_add_one_eq_two] at hh
    exact hh
  let J := (↑F : Set ℕ)ᶜ
  have htail : w N * tailMass p q F ≤ ∑' n : J, f n := by
    have ha := (hp.add hq).subtype (· ∈ J)
    have hb := hf.subtype (· ∈ J)
    unfold tailMass
    rw [← tsum_mul_left]
    apply (ha.mul_left (w N)).tsum_le_tsum _ hb
    intro n
    have hn : N ≤ n.val := le_of_not_gt fun ht => n.property (mem_range.mpr ht)
    exact mul_le_mul_of_nonneg_right (w_mono hn) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  unfold charge
  rw [← hf.sum_add_tsum_compl (s := F), mul_add]
  refine add_le_add hl ((mul_le_mul_of_nonneg_left hH (w_pos _).le).trans ?_)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left htail (by positivity)

theorem charge_limit (h : TracePair T u p q) (N : ℕ) :
    Tendsto (Y (Flow.physical T u) N) (𝓝[<] T)
      (𝓝 (charge N (doubledEnergy u 0) p q)) := by
  let X := Flow.physical T u
  have hp (n : ℕ) : Tendsto (fun t => Truncation.x X t n) (𝓝[<] T) (𝓝 (p n)) :=
    (h.coord n).1
  have hq (n : ℕ) : Tendsto (fun t => Truncation.v X t n) (𝓝[<] T) (𝓝 (q n)) :=
    (h.coord n).2
  have hs := tendsto_finsetSum (range N) fun n _ => (hp n).pow 2
  have hv := tendsto_finsetSum (range N) fun n _ => (hq n).pow 2
  have hH := ((hv.add (hs.const_mul 1)).add ((hs.pow 2).div_const 2)).const_sub X.E
  have hl := tendsto_finsetSum (range N) fun n _ =>
    (((hp n).pow 2).add ((hq n).pow 2)).const_mul (w n)
  rw [show Y (Flow.physical T u) N =
    fun t => charge N X.E (Truncation.x X t) (Truncation.v X t) from
    funext (charge_eq X N)]
  exact hl.add (hH.const_mul (w N))

theorem late_charge (h : TracePair T u p q) (hE : 0 < doubledEnergy u 0)
    (he : phaseEnergy 1 p q = doubledEnergy u 0) (hc : EighthMoment p q) :
    ∃ D > 0, ∀ N : ℕ, ∀ᶠ t in 𝓝[<] T, Y (Flow.physical T u) N t ≤ D := by
  let K := (2+doubledEnergy u 0) * ∑' n, w n * (p n^2 + q n^2)
  refine ⟨|K| + 1,by positivity,?_⟩
  intro N
  have hl := (charge_bound h.psum h.qsum hE he hc N).trans (le_abs_self K)
  exact (charge_limit h N).eventually_le_const
    (hl.trans_lt (lt_add_of_pos_right _ zero_lt_one))

#print axioms charge_bound
#print axioms late_charge

end Prefix.Tail
end Kirchhoff.Sharp

/-!
## Backward comparison across a compact interval

The terminal time is approached for each fixed primary cutoff.
The auxiliary cutoff can depend on both endpoints. The final
constant is independent of both cutoffs and both endpoints.
-/

namespace Kirchhoff.Sharp.Prefix.Tail

open Real Set Filter Finset Necessary
open scoped Topology

variable {X : Flow} {T t : ℝ} {i j N L : ℕ}

variable {B J r : ℝ}

private theorem reverse_sq {Y Y' : ℝ → ℝ} {L : ℝ} (hrt : r ≤ t) (hr : 0 ≤ r)
    (hy : ∀ v ∈ Icc r t, 0 < Y v)
    (hd : ∀ v ∈ Icc r t, HasDerivWithinAt Y (Y' v) (Ici 0) v)
    (hl : ∀ v ∈ Icc r t, |Y' v| ≤ L * Y v ^ 3) :
    1 / Y t ^ 2 ≤ 1 / Y r ^ 2 + 2 * L * (t-r) := by
  have hi (v : ℝ) (hv : v ∈ Icc r t) :
      HasDerivWithinAt (fun x => (Y x ^ 2)⁻¹) (-(2 * Y v * Y' v) / (Y v ^ 2)^2)
        (Icc r t) v := by
    apply ((((hd _ hv).fun_pow 2).inv (pow_ne_zero _ (hy v hv).ne')).mono
      (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hr))).congr_deriv
    norm_num
  have hn (v : ℝ) (hv : v ∈ Icc r t) :
      ‖-(2 * Y v * Y' v) / (Y v ^ 2)^2‖ ≤ 2 * L := by
    have hp := hy v hv
    rw [Real.norm_eq_abs,abs_div,abs_neg,abs_of_nonneg (sq_nonneg (Y v ^ 2)),
      abs_mul,abs_of_pos (by positivity : 0 < 2 * Y v),div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (hl v hv) (by positivity : 0 ≤ 2 * Y v)).trans_eq
      (by ring)
  have hb := (convex_Icc (𝕜 := ℝ) r t).norm_image_sub_le_of_norm_hasDerivWithin_le
    hi hn (Set.left_mem_Icc.mpr hrt) (Set.right_mem_Icc.mpr hrt)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hrt)] at hb
  rw [one_div,one_div]
  linarith only [(abs_le.mp hb).2]

theorem local_estimate (h : X.Valid T) (hs : Truncation.Compatible X T)
    (hr : 0 ≤ r) (ht : t < T) (hrt : r ≤ t)
    (G : ℝ → ℝ) (hk : ∀ v ∈ Icc r t, Control X v (G v))
    (hl : ∀ v ∈ Icc r t, moment X N v ≤ 2 * √X.C * (B + W X N v) ∧
      12 * √X.C * H X N v ≤ 1)
    (hJ : 0 < J) (hbound : 1 + B + scale X * Y X N t ≤ J)
    (hsmall : 2 * speed X * (T-r) ≤ 1/(2*J^2)) :
    moment X N r ≤ 8 * √X.C * J := by
  obtain ⟨L,hn,hcut⟩ := second_cut h hs hr ht N
  have hsub : Icc r t ⊆ Ico 0 T := fun _ hv => ⟨hr.trans hv.1,hv.2.trans_lt ht⟩
  have hg (v : ℝ) (hv : v ∈ Icc r t) := bounds h hs (hsub hv)
  have hm (v : ℝ) (hv : v ∈ Icc r t) :=
    (hg v hv).lower h (hsub hv) (hk v hv) hn (hl v hv).1 (hl v hv).2
  have hv (v : ℝ) (hv : v ∈ Icc r t) := zero_lt_one.trans_le (hm v hv).1
  have hd (v : ℝ) (hx : v ∈ Icc r t) :=
    (hg v hx).derivative_le hn (hm v hx) (hcut v hx _ (hk v hx))
  have hi := reverse_sq (Y := shifted X B N L) (Y' := slope X N L) hrt hr hv
    (fun _ hx => shifted_deriv h (hsub hx) B N L) hd
  have hr' := Set.left_mem_Icc.mpr hrt
  have ht' := Set.right_mem_Icc.mpr hrt
  have h₁ := ((hg t ht').upper h (hsub ht') (hk t ht') hn B).trans hbound
  have h₂ := one_div_le_one_div_of_le (pow_pos (hv t ht') 2)
    (pow_le_pow_left₀ (hv t ht').le h₁ 2)
  have hk' : 0 < speed X := by unfold speed; positivity
  have h₃ := (mul_le_mul_of_nonneg_left
    (show t-r ≤ T-r by linarith only [ht]) (by positivity : 0 ≤ 2 * speed X)).trans hsmall
  have h₄ : 1/(2*J^2) ≤ 1/shifted X B N L r ^ 2 := by
    have he : 1/J^2 = 2*(1/(2*J^2)) := by ring
    linarith only [he,h₂,hi,h₃]
  rw [div_le_div_iff₀ (by positivity) (pow_pos (hv r hr') 2)] at h₄
  have h₅ : shifted X B N L r ≤ 2 * J := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
    linarith only [h₄,sq_nonneg J]
  apply ((hg r hr').moment_le N).trans
  exact (hm r hr').2.trans ((mul_le_mul_of_nonneg_left h₅
    (by positivity : 0 ≤ 4 * √X.C)).trans_eq (by ring))

#print axioms local_estimate

end Kirchhoff.Sharp.Prefix.Tail

/-!
## A terminal criterion at the eighth power

At a full-energy trace the half-frequency moment is enough to
exclude singularity. No trace convergence rate is assumed.
The argument bounds finite charges before taking a spectral limit.
-/

namespace Kirchhoff.Sharp

open Real Set Filter Finset Necessary Escape Dirichlet
open scoped Topology

variable {T : ℝ} {p q : ℕ → ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

namespace Prefix.Tail

theorem late_bound (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (hb : unbounded T u)
    (hD : ∀ d > 0, TailEnergyBound (Flow.physical T u) T d)
    (hcost : ∃ D > 0, ∀ N : ℕ, ∀ᶠ t in 𝓝[<] T, Y (Flow.physical T u) N t ≤ D) :
    ∃ C : ℝ, ∀ᶠ t in 𝓝[<] T, Z (1/8) u t ≤ C := by
  let X := Flow.physical T u
  have h : X.Valid T := valid hu hT
  have hs : Truncation.Compatible X T := strain_hasSum hu
  have hE := h.E_pos hb
  have hc := zero_lt_one.trans_le h.C_ge
  obtain ⟨D,hD',hcost'⟩ := hcost
  obtain ⟨B,hB,hlo⟩ := W_lower h hE hD
  obtain ⟨N₀,hfirst⟩ := first_cut h hD
  obtain ⟨r₀,hr₀,hgood⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (hlo.and hfirst)
  let J := 1 + B + scale X * D
  have hscale : 0 < scale X := by unfold scale; positivity
  have hJ : 0 < J := by unfold J; positivity
  have hid : Tendsto (fun x : ℝ => x) (𝓝[<] T) (𝓝 T) :=
    tendsto_id'.mpr nhdsWithin_le_nhds
  have hnear := (hid.const_sub T).const_mul (2*speed X)
  rw [sub_self,mul_zero] at hnear
  refine ⟨8 * √X.C * J,?_⟩
  filter_upwards [Ico_mem_nhdsLT hT,Ioo_mem_nhdsLT hr₀,
    hnear.eventually_le_const (by positivity : (0:ℝ) < 1/(2*J^2))]
    with r hr hr' hsmall
  apply le_of_tendsto (control hu hr).weighted.tendsto_sum_nat
  filter_upwards [eventually_ge_atTop N₀] with N hn
  obtain ⟨t,ht,hcost''⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hr.2)).and
    (hcost' N)).exists
  have hsub : Icc r t ⊆ Ico 0 T := fun _ hv => ⟨hr.1.trans hv.1,hv.2.trans_lt ht.2⟩
  have hsub' : Icc r t ⊆ Ioo r₀ T := fun _ hv => ⟨hr'.1.trans_le hv.1,hv.2.trans_lt ht.2⟩
  have hj : 1 + B + scale X * Y X N t ≤ J :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hcost'' hscale.le)
  apply local_estimate h hs hr.1 ht.2 ht.1.le (Z (1/8) u)
    (fun _ hv => control hu (hsub hv)) _ hJ hj hsmall
  intro v hv
  have hv' := hgood (hsub' hv)
  exact ⟨hv'.1 _ (control hu (hsub hv)) N,hv'.2 _ (control hu (hsub hv)) N hn⟩

end Prefix.Tail

theorem TracePair.bounded_of_eighth (h : TracePair T u p q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (he : phaseEnergy 1 p q = doubledEnergy u 0) (hc : EighthMoment p q) :
    ¬ unbounded T u := by
  intro hb
  have hD : ∀ d > 0, TailEnergyBound (Flow.physical T u) T d := by
    intro d hd
    exact TailEnergyBound.of_trace hu hT h.coord h.psum h.qsum (by linarith only [hd,he])
  have hcost := Prefix.Tail.late_charge h ((valid hu hT).E_pos hb) he hc
  obtain ⟨C,hC⟩ := Prefix.Tail.late_bound hu hT hb hD hcost
  let S := √(√(1+2*doubledEnergy u 0))
  have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id'.mpr nhdsWithin_le_nhds
  have hsub : Tendsto (fun d => T-d) (𝓝[>] (0:ℝ)) (𝓝[<] T) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [sub_zero] using hid.const_sub T
    · filter_upwards [self_mem_nhdsWithin] with d hd using sub_lt_self T hd
  have hsmall := ((hid.rpow_const (p := 1/2) (Or.inr (by norm_num))).mul_const C).const_mul S
  rw [Real.zero_rpow (by norm_num : (1:ℝ)/2 ≠ 0),zero_mul,mul_zero] at hsmall
  obtain ⟨d,hp,hd,hcut,hl⟩ := ((universal_eighth_peaks hu hT hb).and_eventually
    ((eventually_mem_set.mpr (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] (0:ℝ))).and
      ((hsub.eventually hC).and (hsmall.eventually_le_const zero_lt_one)))).exists
  exact hp.not_ge ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcut
    (Real.rpow_pos_of_pos (show 0 < d from hd) (1/2)).le) (sqrt_nonneg _)).trans hl)

theorem TracePair.bounded_iff_eighth (h : TracePair T u p q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) :
    ¬ unbounded T u ↔ phaseEnergy 1 p q = doubledEnergy u 0 ∧ EighthMoment p q := by
  refine ⟨?_,fun he => h.bounded_of_eighth hu hT he.1 he.2⟩
  intro hb
  obtain ⟨he,hc⟩ := (h.bounded_iff hu hT).mp hb
  exact ⟨he,hc.eighth⟩

theorem TracePair.unbounded_iff_defect_eighth (h : TracePair T u p q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) (hc : EighthMoment p q) :
    unbounded T u ↔ phaseEnergy 1 p q < doubledEnergy u 0 := by
  refine ⟨fun hb => h.bound.lt_of_ne fun he => h.bounded_of_eighth hu hT he hc hb,?_⟩
  intro hg
  by_contra hb
  exact hg.ne ((h.bounded_iff_eighth hu hT).mp hb).1

theorem TracePair.bounded_iff_strong_eighth (h : TracePair T u p q)
    (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) :
    ¬ unbounded T u ↔
      Tendsto (physicalPath u T hu.energy_domains) (𝓝[<] T) (𝓝 h.state) ∧
        EighthMoment p q := by
  rw [h.strong_iff hu hT,h.graph_energy,h.bounded_iff_eighth hu hT]

#print axioms Prefix.Tail.late_bound
#print axioms TracePair.bounded_of_eighth
#print axioms TracePair.bounded_iff_eighth
#print axioms TracePair.unbounded_iff_defect_eighth
#print axioms TracePair.bounded_iff_strong_eighth

end Kirchhoff.Sharp
