module

public import Kirchhoff.Sharp.DilationBlock

@[expose] public section

/-!
# Constructing a normalized clock when the upper index can equal one

Taking a supremum of all future samples with the inverse frequency
scaling removes any upward fluctuations of the sampling durations.
The supremum preserves the lower growth over a fixed number of steps.
Geometric smoothing then gives the one-step lower growth.
-/

noncomputable section
namespace Kirchhoff.Sharp.Grid

open Real Set Gevrey

variable {a b C M : ℝ} {k : ℕ} {φ : ℝ → ℝ}

/-- The upper ratio on durations can have an arbitrary multiplicative
constant independent of both sample indices. -/
theorem envelope (ha : 1 < a) (ha' : b ≤ a^k) (hb : 0 < b)
    (hm : MonotoneOn φ (Ioi 0))
    (hl : ∀ x ≥ (1 : ℝ), 2 * φ x ≤ φ (b*x))
    (hu : ∀ x ≥ (1 : ℝ), ∀ y ≥ x, φ y / y ≤ C * (φ x / x)) :
    ∃ S : ℕ → ℝ, Monotone S ∧
      (∀ j : ℕ, φ (a^j) ≤ S j ∧ S j ≤ C * φ (a^j)) ∧
      ∀ j, 2 * S j ≤ S (j+k) ∧ S (j+k) ≤ a^k * S j := by
  have ha₀ := zero_lt_one.trans ha
  let F := fun j n : ℕ => φ (a^(j+n)) / a^n
  let S := fun j : ℕ => sSup (Set.range (F j))
  have upper (j n : ℕ) : F j n ≤ C * φ (a^j) := by
    have h := hu (a^j) (one_le_pow₀ ha.le) (a^(j+n))
      (pow_le_pow_right₀ ha.le (Nat.le_add_right ..))
    unfold F
    rw [div_le_iff₀ (by positivity : 0 < a^(j+n))] at h
    apply (div_le_iff₀ (pow_pos ha₀ n)).mpr
    apply h.trans_eq
    rw [pow_add]
    field_simp
  have bounded (j : ℕ) : BddAbove (Set.range (F j)) := by
    refine ⟨C*φ (a^j), ?_⟩
    rintro _ ⟨n,rfl⟩
    exact upper j n
  have le (j n : ℕ) : F j n ≤ S j :=
    le_csSup (bounded j) (Set.mem_range_self n)
  have bound (j : ℕ) (T : ℝ) (h : ∀ n, F j n ≤ T) : S j ≤ T := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨n,rfl⟩
    exact h n
  refine ⟨S, ?_, fun j => ⟨by simpa [F] using le j 0, bound j _ (upper j)⟩, ?_⟩
  · intro i j hij
    apply bound
    intro n
    exact (div_le_div_of_nonneg_right
      (hm (pow_pos ha₀ (i+n)) (pow_pos ha₀ (j+n))
        (pow_le_pow_right₀ ha.le (Nat.add_le_add_right hij n))) (pow_pos ha₀ n).le).trans
      (le j n)
  intro j
  constructor
  · rw [mul_comm, ← le_div_iff₀ two_pos]
    apply bound
    intro n
    rw [le_div_iff₀ two_pos, mul_comm]
    apply le_trans _ (le (j+k) n)
    unfold F
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (pow_pos ha₀ n).le
    apply (hl _ (one_le_pow₀ ha.le)).trans
    apply hm (mul_pos hb (pow_pos ha₀ _)) (pow_pos ha₀ _)
    rw [show j+k+n = k+(j+n) by omega, pow_add a k]
    exact mul_le_mul_of_nonneg_right ha' (pow_pos ha₀ _).le
  · apply bound
    intro n
    apply le_trans _ (mul_le_mul_of_nonneg_left (le j (k+n)) (pow_pos ha₀ k).le)
    unfold F
    rw [Nat.add_assoc, pow_add a k]
    exact le_of_eq (by field_simp)

private theorem normalize {G : ℕ → ℝ} {u : ℝ} (ha : 1 < a) (hu : 1 < u)
    (hM : 0 < M) (hp : ∀ j : ℕ, 0 < φ (a^j))
    (hs : Summable (fun j : ℕ => φ (a^j) / a^j))
    (hG : ∀ j : ℕ, φ (a^j) ≤ G j ∧ G j ≤ M * φ (a^j))
    (hr : ∀ j : ℕ, G j * u ≤ G (j+1) ∧ G (j+1) ≤ G j * a) :
    ∃ L : Shift, 1 < a * L.d ∧ ∃ A > 0, ∀ j : ℕ,
      φ (a^j) ≤ A * (a^j * L.w j) ∧ A * (a^j * L.w j) ≤ M * φ (a^j) := by
  have ha₀ := zero_lt_one.trans ha
  have hg (j : ℕ) := (hp j).trans_le (hG j).1
  have hg₀ := hg 0
  let w (j : ℕ) := G j / (G 0 * a^j)
  have hw (j : ℕ) : 0 < w j := div_pos (hg j) (by positivity)
  have hstep (j : ℕ) : w j * (u/a) ≤ w (j+1) := by
    unfold w
    rw [pow_succ]
    field_simp
    exact (hr j).1
  have hm : Antitone w := by
    apply antitone_nat_of_succ_le
    intro j
    unfold w
    rw [pow_succ]
    field_simp
    exact (hr j).2.trans_eq (mul_comm _ _)
  have ht : Summable w := by
    apply Summable.of_nonneg_of_le (fun j => (hw j).le) _ (hs.mul_left (M/G 0))
    intro j
    unfold w
    apply (div_le_iff₀ (by positivity : 0 < G 0 * a^j)).mpr
    exact (hG j).2.trans_eq (by field_simp)
  let L : Shift := ⟨w, u/a, by simp [w,hg₀.ne'], hw, hm, hstep, ht⟩
  refine ⟨L,?_,G 0,hg₀,?_⟩
  · change 1 < a * (u/a)
    rwa [mul_div_cancel₀ _ ha₀.ne']
  intro j
  have he : G 0 * (a^j * L.w j) = G j := by
    change G 0 * (a^j * (G j / (G 0 * a^j))) = G j
    field_simp
  rw [he]
  exact hG j

theorem profile (ha : 1 < a) (hb : 1 < b) (hc : 0 < C)
    (hp : ∀ x > 0, 0 < φ x) (hm : MonotoneOn φ (Ioi 0))
    (hl : ∀ x ≥ (1 : ℝ), 2 * φ x ≤ φ (b*x))
    (hu : ∀ x ≥ (1 : ℝ), ∀ y ≥ x, φ y / y ≤ C * (φ x / x))
    (hs : Summable (fun j : ℕ => φ (a^j) / a^j)) :
    ∃ L : Shift, 1 < a * L.d ∧ ∃ A > 0, ∃ M > 0, ∀ j : ℕ,
      φ (a^j) ≤ A * (a^j * L.w j) ∧ A * (a^j * L.w j) ≤ M * φ (a^j) := by
  have ha₀ := zero_lt_one.trans ha
  obtain ⟨k,hk'⟩ := pow_unbounded_of_one_lt b ha
  have hk : 0 < k := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, pow_zero] at hk'
    exact hk'.not_ge hb.le
  obtain ⟨S,hS,hcmp,hr⟩ := envelope ha hk'.le (zero_lt_one.trans hb) hm hl hu
  have hφ (j : ℕ) := hp _ (pow_pos ha₀ j)
  have hpos (j : ℕ) := (hφ j).trans_le (hcmp j).1
  obtain ⟨G,hG,hg⟩ := Dilation.smooth hk hpos hS two_pos (pow_pos ha₀ k) hr
  rw [Real.pow_rpow_inv_natCast ha₀.le hk.ne'] at hg
  have hG' (j : ℕ) : φ (a^j) ≤ G j ∧ G j ≤ (a^k*C) * φ (a^j) := by
    refine ⟨(hcmp j).1.trans (hG j).1,(hG j).2.trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hcmp j).2 (by positivity)
  have hM := mul_pos (pow_pos ha₀ k) hc
  obtain ⟨L,hL,A,hA,he⟩ := normalize ha
    (Real.one_lt_rpow (by norm_num : (1:ℝ)<2) (by positivity : (0:ℝ) < (k:ℝ)⁻¹))
    hM hφ hs hG' hg
  exact ⟨L,hL,A,hA,_,hM,he⟩

#print axioms profile

end Kirchhoff.Sharp.Grid
