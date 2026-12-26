module

public import Kirchhoff.Sharp.AsymptoticQuartic
public import Kirchhoff.Sharp.AsymptoticCritical
public import Kirchhoff.Sharp.NecessaryDefectSplit

@[expose] public section

/-!
# Uniform estimates for the truncated quartic energy

Small energy outside a fixed finite set makes the correction small
relative to the critical moment when that moment is large. A second
and independent cutoff bounds the coefficient-derivative error on
any given compact time interval by using the continuous second moment.
-/

noncomputable section
namespace Kirchhoff.Sharp.Quartic

open Real Set Filter Finset Necessary
open scoped Topology

variable {X : Flow} {T t s δ : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

private theorem hasSum_part (f : ℕ → ℝ) (F : Finset ℕ) :
    HasSum (fun n => if n ∈ F then f n else 0) (∑ n ∈ F, f n) := by
  rw [show (∑ n ∈ F, f n) = ∑ n ∈ F, if n ∈ F then f n else 0 from
    Finset.sum_congr rfl (fun _ hn => (ite_eq_left hn).symm)]
  exact hasSum_sum_of_ne_finset_zero fun _ hn => ite_eq_right hn

private theorem sum_D (h : X.Valid T) (ht : t ∈ Ico 0 T) (F : Finset ℕ) :
    (∑ n ∈ F, X.D n t) ≤ √X.C * X.E := by
  have he := (h.energy t ht).mul_left √X.C
  exact (sum_le_sum (s := F) (fun n _ => (h.D_comparison n ht).2)).trans
    ((he.summable.sum_le_tsum F (fun n _ => mul_nonneg (sqrt_nonneg _) (X.e_nonneg n t))).trans
      (he.tsum_eq.trans_le (mul_le_mul_of_nonneg_left
        (sub_le_self _ (by positivity)) (sqrt_nonneg _))))

theorem pair_small (h : X.Valid T) (hδ : 0 < δ)
    (hD : ∀ D > 0, TailEnergyBound X T D) :
    ∃ A : ℝ, ∀ᶠ t in 𝓝[<] T, ∀ F : Finset ℕ,
      bilinear pairAction X F t ≤ A + δ * linear Flow.D X F t := by
  have hC : 0 < √X.C := sqrt_pos.mpr (zero_lt_one.trans_le h.C_ge)
  let D := δ / √X.C
  have hD' : 0 < D := div_pos hδ hC
  obtain ⟨S,hS⟩ := hD D hD'
  obtain ⟨R,hR⟩ := (S.finite_toSet.image freq).bddAbove
  let B := max R 0
  have hB : 0 ≤ B := le_max_right ..
  have hE : 0 ≤ X.E := by
    have he := h.energy _ h.zero
    exact (tsum_nonneg (fun n => X.e_nonneg n 0)).trans
      (he.tsum_eq.trans_le (sub_le_self _ (by positivity)))
  let A := √X.C * (B * X.E)
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨A * (√X.C * X.E),?_⟩
  filter_upwards [hS,Ico_mem_nhdsLT h.positive] with t hsmall ht F
  have he := h.energy t ht
  have hs := hasSum_part (fun n => X.e n t) S
  have hcut (n : ℕ) : (∑ m ∈ F, kernel n m * X.D m t) ≤ A + δ * freq n := by
    have hi := (((he.mul_left B).add ((he.sub hs).mul_left (freq n)))).mul_left √X.C
    have hk (m : ℕ) : kernel n m * X.D m t ≤
        √X.C * (B * X.e m t + freq n * (X.e m t - if m ∈ S then X.e m t else 0)) := by
      refine le_trans (mul_le_mul_of_nonneg_left (h.D_comparison m ht).2
        (kernel_nonneg n m)) ?_
      rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ hC.le
      by_cases hm : m ∈ S
      · rw [ite_eq_left hm,sub_self,mul_zero,add_zero]
        have hm' : freq m ≤ R := hR (mem_image_of_mem _ hm)
        exact mul_le_mul_of_nonneg_right
          ((kernel_right n m).trans (hm'.trans (le_max_left ..))) (X.e_nonneg m t)
      rw [ite_eq_right hm,sub_zero]
      exact (mul_le_mul_of_nonneg_right (kernel_left n m) (X.e_nonneg m t)).trans
        (le_add_of_nonneg_left (mul_nonneg hB (X.e_nonneg m t)))
    refine (sum_le_sum (s := F) (fun m _ => hk m)).trans
      ((hi.summable.sum_le_tsum F (fun m _ => (mul_nonneg (kernel_nonneg n m)
        (action_nonneg h ht m)).trans (hk m))).trans (hi.tsum_eq.trans_le ?_))
    have h₁ := mul_le_mul_of_nonneg_left (sub_le_self X.E
      (by positivity : 0 ≤ (X.c t - 1)^2/2)) hB
    have h₂ := mul_le_mul_of_nonneg_left hsmall (freq_pos n).le
    refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hC.le).trans_eq ?_
    unfold A D
    field_simp
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (sum_D h ht F) hA) le_rfl)
  rw [linear,Finset.mul_sum,Finset.mul_sum, ← Finset.sum_add_distrib]
  refine sum_le_sum fun n _ => ?_
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (hcut n) (action_nonneg h ht n)).trans_eq
    (by ring))
  rw [Finset.sum_mul]
  exact (sum_congr rfl (fun m _ => by unfold pairAction; ring)).le

private theorem partial_sum (h : X.Valid T) (ht : t ∈ Ico 0 T)
    {N : ℕ} {δ z : ℝ} {f : ℕ → ℝ} (hN : 0 < (N : ℝ))
    (hcut : X.M2 t ≤ δ * N) (hf : HasSum f z)
    (hle : ∀ n, |f n| ≤ freq n * X.e n t) :
    |(∑ n ∈ range N, f n) - z| ≤ δ := by
  have hs := (hasSum_part f (range N)).sub hf
  have hm := (h.mass t ht).div_const (N:ℝ)
  have hb (n : ℕ) :
      |(if n ∈ range N then f n else 0) - f n| ≤ freq n ^ 2 * X.e n t / N := by
    have he := X.e_nonneg n t
    by_cases hn : n ∈ range N
    · rw [ite_eq_left hn,sub_self,abs_zero]
      positivity
    have hn' : (N:ℝ) ≤ n := Nat.cast_le.mpr (not_lt.mp (mt mem_range.mpr hn))
    have hx : (N:ℝ) ≤ freq n := hn'.trans (le_add_of_nonneg_right zero_le_one)
    rw [ite_eq_right hn,zero_sub,abs_neg]
    apply (hle n).trans
    rw [le_div_iff₀ hN]
    exact (mul_le_mul_of_nonneg_left hx (mul_nonneg (freq_pos n).le he)).trans_eq (by ring)
  refine le_trans ?_ ((div_le_iff₀ hN).mpr hcut)
  rw [abs_le]
  exact ⟨hasSum_le (fun n => (abs_le.mp (hb n)).1) hm.neg hs,
    hasSum_le (fun n => (abs_le.mp (hb n)).2) hs hm⟩

theorem uniform_cut (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hδ : 0 < δ) (hs : s ∈ Ico 0 T) (ht : t ∈ Ico 0 T) :
    let X := Flow.physical T u
    ∃ F : Finset ℕ, ∀ r ∈ Icc s t,
      |linear b X F r - X.z r| ≤ δ ∧
      Z (1/4) u r ≤ √X.C * linear Flow.D X F r + δ ∧
      linear Flow.D X F r ≤ √X.C * Z (1/4) u r := by
  let X := Flow.physical T u
  have h : X.Valid T := valid hu hT
  have hsub : Icc s t ⊆ Ico 0 T := fun _ hr => ⟨hs.1.trans hr.1,hr.2.trans_lt ht.2⟩
  obtain ⟨R,hR⟩ := isCompact_Icc.bddAbove_image (h.cont.mono hsub)
  obtain ⟨N,hN⟩ := exists_nat_gt (max (R/δ) 0)
  have hn : 0 < (N:ℝ) := (le_max_right ..).trans_lt hN
  refine ⟨range N,?_⟩
  intro r hr
  have hr' := hsub hr
  have hcut : X.M2 r ≤ δ * N := (show X.M2 r ≤ R from hR
    (mem_image_of_mem _ hr)).trans ((div_le_iff₀' hδ).mp ((le_max_left ..).trans hN.le))
  have hz : HasSum (fun n => freq n * b X n r) (X.z r) := by
    refine (stiffness_derivative_sum hu hr').congr_fun fun n => ?_
    unfold b X
    ring
  have hm := critical_sum hu hr'
  have hnn (n : ℕ) : 0 ≤ freq n * X.e n r := mul_nonneg (freq_pos n).le (X.e_nonneg n r)
  refine ⟨partial_sum h hr' hn hcut hz ?_,?_,?_⟩
  · intro n
    rw [abs_mul,abs_of_pos (freq_pos n)]
    apply mul_le_mul_of_nonneg_left _ (freq_pos n).le
    rw [abs_le,b,Flow.e]
    constructor <;> linarith only [sq_nonneg (X.p n r + freq n * X.q n r),
      sq_nonneg (X.p n r - freq n * X.q n r)]
  · have ha := (abs_le.mp (partial_sum h hr' hn hcut hm
      (fun n => (abs_of_nonneg (hnn n)).le))).1
    have hb : (∑ n ∈ range N, freq n * X.e n r) ≤ √X.C * linear Flow.D X (range N) r := by
      rw [linear,Finset.mul_sum]
      refine sum_le_sum fun n _ => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (h.D_comparison n hr').1 (freq_pos n).le
    change -δ ≤ (∑ n ∈ range N, freq n * X.e n r) - Z (1/4) u r at ha
    linarith only [ha,hb]
  · have hi := (hm.summable.sum_le_tsum (range N) (fun n _ => hnn n)).trans_eq hm.tsum_eq
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (sqrt_nonneg X.C))
    rw [Finset.mul_sum]
    refine sum_le_sum fun n _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.D_comparison n hr').2 (freq_pos n).le

#print axioms pair_small
#print axioms uniform_cut

end Kirchhoff.Sharp.Quartic
