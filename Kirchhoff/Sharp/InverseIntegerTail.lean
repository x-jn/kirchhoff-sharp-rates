module

public import Kirchhoff.Sharp.InverseIntegerCriterion
public import Kirchhoff.Sharp.InverseSampleNecessary

@[expose] public section

/-!
# The discrete quasianalytic tail

For x at least one, the tail sums v(n)/n² over the strict integer
half-line n > x. The estimates compare each summand with a difference
of two consecutive continuous tails and then telescope.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Necessary Gevrey MeasureTheory
open scoped Topology

def integerTerm (v : ℕ → ℝ) (k : ℕ) := v (k+1) / freq k ^ 2

def integerTail (v : ℕ → ℝ) (x : ℝ) := ∑' k : ℕ, integerTerm v (⌊x⌋₊ + k)

variable {v : ℕ → ℝ} {ψ : ℝ → ℝ} {K C : ℝ}

private theorem integer_step (hv : IntegerWeight v) (hm : MonotoneOn ψ (Ici 1))
    (hi : IntegrableOn (fun x => ψ x / x^2) (Ioi 1))
    (hC : 0 < C) (hd : ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, n ≤ m → v m / m ≤ C * (v n / n))
    (hK : 0 < K) (hc : ∀ n : ℕ, 1 ≤ n → ψ n ≤ v n ∧ v n ≤ K * ψ n) (n : ℕ) (hn : 1 ≤ n) :
    let δ := continuousTail ψ n - continuousTail ψ ((n+1:ℕ):ℝ)
    0 < integerTerm v n ∧ integerTerm v n ≤ C*K*δ ∧ δ ≤ 2 * integerTerm v n := by
  have hx : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hx' := one_pos.trans_le hx
  have hy : (n:ℝ) < freq n := by unfold freq; linarith
  have hy' := hx'.trans hy
  have hpos := hv.positive (n+1) (Nat.succ_pos n)
  have hfy : ((n+1:ℕ):ℝ) = freq n := by simp [freq]
  have h₁ := hd n hn (n+1) (Nat.le_succ n)
  have h₂ := (hc (n+1) (Nat.succ_pos n)).1
  rw [hfy] at h₁ h₂
  obtain ⟨hl,hu⟩ := continuousTail_secant hm hx' hx hy (hi.mono_set (Ioi_subset_Ioi hx))
  have hfrac : 1/(n:ℝ) - 1/freq n = 1/(n:ℝ) * (1/freq n) := by
    field_simp
    unfold freq
    ring
  have hhalf : 1/(n:ℝ) ≤ 2/freq n := by
    rw [div_le_div_iff₀ hx' hy']
    unfold freq
    linarith only [hx]
  have hinc := (one_div_le_one_div_of_le hx' hy.le)
  have hp := (mul_pos hC hK).le
  dsimp only
  rw [hfy]
  refine ⟨div_pos hpos (pow_pos hy' _),?_,?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_left hl hp)
    rw [hfrac]
    calc
      _ = v (n+1) / freq n / freq n := by unfold integerTerm; field_simp
      _ ≤ C * (v n / n) / freq n := div_le_div_of_nonneg_right h₁ hy'.le
      _ ≤ C * (K * ψ n / n) / freq n := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hc n hn).2 hx'.le) hC.le) hy'.le
      _ = _ := by field_simp
  · apply hu.trans
    apply le_trans (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hinc))
    rw [hfrac]
    calc
      _ ≤ (2/freq n * (1/freq n)) * v (n+1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhalf
          (one_div_pos.mpr hy').le) hpos.le
      _ = _ := by unfold integerTerm; field_simp

private theorem series_bounds (hv : IntegerWeight v) (hm : MonotoneOn ψ (Ici 1))
    (hi : IntegrableOn (fun x => ψ x / x^2) (Ioi 1))
    (hC : 0 < C) (hd : ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, n ≤ m → v m / m ≤ C * (v n / n))
    (hK : 0 < K) (hc : ∀ n : ℕ, 1 ≤ n → ψ n ≤ v n ∧ v n ≤ K * ψ n)
    (m : ℕ) (hm' : 1 ≤ m) :
    Summable (fun k : ℕ => integerTerm v (m+k)) ∧
    continuousTail ψ m ≤ 2 * ∑' k : ℕ, integerTerm v (m+k) ∧
    (∑' k : ℕ, integerTerm v (m+k)) ≤ C*K * continuousTail ψ m := by
  let f := fun k : ℕ => continuousTail ψ ((m+k:ℕ):ℝ)
  have hstep (k : ℕ) : 0 < integerTerm v (m+k) ∧
      integerTerm v (m+k) ≤ C*K*(f k - f (k+1)) ∧ f k - f (k+1) ≤ 2 * integerTerm v (m+k) := by
    simpa only [f,Nat.add_assoc] using
      integer_step hv hm hi hC hd hK hc (m+k) (hm'.trans (Nat.le_add_right _ _))
  have hdiff (k : ℕ) : 0 ≤ f k - f (k+1) :=
    (pos_of_mul_pos_right ((hstep k).1.trans_le (hstep k).2.1) (mul_pos hC hK).le).le
  have ht : Tendsto (fun k : ℕ => ((m+k:ℕ):ℝ)) atTop atTop := by
    simp_rw [Nat.cast_add]
    exact tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have hf : Tendsto f atTop (𝓝 0) :=
    (show Tendsto (continuousTail ψ) atTop (𝓝 0) from tendsto_integral_Ioi_zero tendsto_id).comp ht
  have hs : HasSum (fun k : ℕ => f k - f (k+1)) (continuousTail ψ m) := by
    apply (hasSum_iff_tendsto_nat_of_nonneg hdiff _).mpr
    simp_rw [Finset.sum_range_sub' f]
    simpa only [f,Nat.add_zero,sub_zero] using hf.const_sub (f 0)
  have hseq := Summable.of_nonneg_of_le (fun k => (hstep k).1.le)
    (fun k => (hstep k).2.1) (hs.summable.mul_left (C*K))
  refine ⟨hseq,?_,?_⟩
  · apply hs.tsum_eq.symm.trans_le
    apply (hs.summable.tsum_le_tsum (fun k => (hstep k).2.2) (hseq.mul_left 2)).trans_eq
    rw [tsum_mul_left]
  · apply (hseq.tsum_le_tsum (fun k => (hstep k).2.1)
      (hs.summable.mul_left (C*K))).trans_eq
    rw [tsum_mul_left,hs.tsum_eq]

private theorem floor_tail (hp : 0 < ψ 1) (hm : MonotoneOn ψ (Ici 1))
    (hi : IntegrableOn (fun x => ψ x / x^2) (Ioi 1))
    {x : ℝ} (hx : 1 ≤ x) :
    continuousTail ψ x ≤ continuousTail ψ ⌊x⌋₊ ∧
      continuousTail ψ ⌊x⌋₊ ≤ 2 * continuousTail ψ x := by
  have hx' := one_pos.trans_le hx
  have hn : (1:ℝ) ≤ ⌊x⌋₊ := by
    exact_mod_cast ((Nat.one_le_floor_iff x).mpr hx)
  have hn' := one_pos.trans_le hn
  have hnx := Nat.floor_le hx'.le
  have hi' := hi.mono_set (Ioi_subset_Ioi hn)
  obtain ⟨hi₀,hp₀,h₀⟩ := continuousTail_restrict hp hm hn' hn hnx hi'
  refine ⟨h₀,?_⟩
  rcases eq_or_lt_of_le hnx with he|he
  · rw [he]
    exact le_mul_of_one_le_left hp₀.le one_le_two
  have hs := (continuousTail_secant hm hn' hn he hi').2
  have h₂ : (1:ℝ) / ⌊x⌋₊ ≤ 2/x := by
    rw [div_le_div_iff₀ hn' hx']
    linarith only [Nat.lt_floor_add_one x,hn]
  have h₃ := hp.trans_le (hm le_rfl hx hx)
  have h₄ : (1/(⌊x⌋₊:ℝ) - 1/x) * ψ x ≤ ψ x / x := by
    apply le_trans (mul_le_mul_of_nonneg_right (sub_le_sub h₂ (le_refl (1/x))) h₃.le)
    exact le_of_eq (by field_simp; ring)
  have h₅ := continuousTail_lower hp hm hx' hx hi₀
  linarith only [hs,h₄,h₅]

theorem IntegerWeight.summable_tail (h : IntegerWeight v) :
    Summable (integerTerm v) ∧
    Comparable atTop (integerTail v) (continuousTail (lowerWeight (integerExtension v))) := by
  let φ := physicalWeight (integerExtension v)
  let ψ := lowerWeight φ
  obtain ⟨S,hS,hw⟩ := h.natural.2.physical h.natural.1 one_lt_two
  have hg := hS.growth.le
  have hp : 0 < ψ 1 := hw.lowerWeight_pos one_lt_two hg one_pos
  have hm : MonotoneOn ψ (Ici 1) :=
    (hw.lowerWeight_mono one_lt_two hg).mono (Ici_subset_Ioi.mpr one_pos)
  obtain ⟨_,_,_,_,h₁⟩ := (hw.minorant one_lt_two hg).tail_bounds one_lt_two hp hm one_pos one_pos
  have hi := (h₁ 0 1 le_rfl (by simp) (by simp)).1
  obtain ⟨K,hK,h₂⟩ := hw.lowerWeight_compare one_lt_two hg
  obtain ⟨C,hC,hd⟩ := h.durations
  have hc (n : ℕ) (hn : 1 ≤ n) : ψ n ≤ v n ∧ v n ≤ K * ψ n := by
    have hx : (1:ℝ) ≤ n := by exact_mod_cast hn
    have he : φ n = v n := by simp only [φ,physicalWeight,max_eq_right hx,integerExtension_natCast]
    rw [← he]
    exact (h₂ n hx).2
  have h₃ := series_bounds h hm hi hC hd hK hc
  have hs : Summable (integerTerm v) := by
    apply (summable_nat_add_iff 1).mp
    simpa only [Nat.add_comm 1] using (h₃ 1 le_rfl).1
  have h₄ : Comparable atTop (integerTail v) (continuousTail ψ) := by
    refine ⟨1/2,by norm_num,2*(C*K),by positivity,?_⟩
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    obtain ⟨_,hl,hu⟩ := h₃ _ ((Nat.one_le_floor_iff x).mpr hx)
    obtain ⟨hl',hu'⟩ := floor_tail hp hm hi hx
    unfold integerTail
    constructor
    · linarith only [hl,hl']
    · exact hu.trans ((mul_le_mul_of_nonneg_left hu' (mul_pos hC hK).le).trans_eq (by ring))
  have he : ∀ x ≥ 1, φ x = integerExtension v x :=
    fun _ hx => congrArg (integerExtension v) (max_eq_right hx)
  exact ⟨hs,h₄.congr EventuallyEq.rfl (minorant_tail_eq_on_physical he)⟩

#print axioms IntegerWeight.summable_tail

end Kirchhoff.Sharp
