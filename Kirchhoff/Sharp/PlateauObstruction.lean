module

public import Kirchhoff.Sharp.Plateau
public import Kirchhoff.Sharp.Window

@[expose] public section

/-!
# Persistence of the plateau obstruction under a change of dilation

The only information required about the weight is its dyadic values.
Changing the base of the geometric frequency grid loses a bounded factor
in the number of saturated terms, independent of the generation.
-/

noncomputable section
namespace Kirchhoff.Sharp.Plateau

open Gevrey Finset Filter

variable {a : ℝ} {Q : Shift} {φ : ℝ → ℝ}

private theorem compress {J B : ℝ} (hJ : W 0 ≤ J^2) (hB : 0 < B)
    {k : ℕ} (hk : 0 < k) :
    ∃ l n : ℕ, (∀ j < n, 1 ≤ J^2 * 2^l * profile.w (k*j)) ∧
      B * (J^2 * 2^l * profile.w l) < n := by
  have hk₀ : (0:ℝ) < k := by exact_mod_cast hk
  obtain ⟨l,s,hh,hs⟩ := unbounded hJ (mul_pos hk₀ hB)
  have hw := profile.positive l
  have hne : s.Nonempty := by
    apply card_pos.mp
    have h : (0:ℝ) < s.card := lt_of_le_of_lt (by positivity) hs
    exact_mod_cast h
  let M := s.max' hne
  let n := M / k + 1
  refine ⟨l,n,?_,?_⟩
  · intro j hj
    have h : k*j ≤ M := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hk).mp (Nat.le_of_lt_succ hj)
    exact (hh M (max'_mem s hne)).trans
      (mul_le_mul_of_nonneg_left (profile.decreasing h) (by positivity))
  · have hsub : s ⊆ range (k*n) := by
      intro i hi
      apply mem_range.mpr
      rw [mul_comm]
      exact lt_of_le_of_lt (le_max' s i hi)
        ((Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self (M/k)))
    have hsn : s.card ≤ k*n := (card_le_card hsub).trans_eq (card_range _)
    apply lt_of_mul_lt_mul_left _ hk₀.le
    rw [← mul_assoc]
    exact hs.trans_le (by exact_mod_cast hsn)

private theorem compare_grid (ha : 1 < a)
    (hφ : ∀ j : ℕ, φ (2^j) = 2^j * profile.w j)
    (hw : Window a Q φ) :
    ∃ k : ℕ, 0 < k ∧ ∃ C > 0, ∀ j : ℕ, profile.w (k*j) ≤ C * Q.w j := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt a one_lt_two
  have hk' : 0 < k := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at hk
    exact ha.not_ge hk.le
  obtain ⟨_,_,C,hC,h⟩ := hw (1/2) (by norm_num) 1 zero_lt_one
  refine ⟨k,hk',2*C,by positivity,?_⟩
  intro j
  obtain ⟨m,hm,hm'⟩ := exists_nat_pow_near (one_le_pow₀ (n := j) ha.le) one_lt_two
  have hmk : m ≤ k*j := by
    apply (pow_le_pow_iff_right₀ (one_lt_two : (1:ℝ) < 2)).mp
    rw [pow_mul]
    exact hm.trans (pow_le_pow_left₀ (zero_lt_one.trans ha).le hk.le _)
  rw [pow_succ] at hm'
  have h₂ := (h j (2^m) (by linarith) (by rwa [one_mul])).2
  rw [hφ] at h₂
  have ha₀ := zero_lt_one.trans ha
  apply (profile.decreasing hmk).trans
  apply le_of_mul_le_mul_left _ (by positivity : 0 < a^j)
  calc
    _ ≤ 2^m * 2 * profile.w m :=
      mul_le_mul_of_nonneg_right hm'.le (profile.positive _).le
    _ = 2 * (2^m * profile.w m) := by ring
    _ ≤ 2 * (C * (a^j * Q.w j)) := mul_le_mul_of_nonneg_left h₂ zero_le_two
    _ = _ := by ring

/-- The saturated count divided by the wait scale is unbounded at every
frequency ratio, for any schedule satisfying the window comparison. -/
theorem saturated (ha : 1 < a)
    (hφ : ∀ j : ℕ, φ (2^j) = 2^j * profile.w j)
    (hw : Window a Q φ) :
    ∃ Z > 0, ∀ J : ℝ, W 0 ≤ J^2 → ∀ B > 0, ∃ l n : ℕ,
      (∀ j < n, 1 ≤ Z * J^2 * a^l * Q.w j) ∧ B * (J^2 * a^l * Q.w l) < n := by
  obtain ⟨k,hk,C,hC,h⟩ := compare_grid ha hφ hw
  obtain ⟨c,hc,_,_,h'⟩ := hw 1 zero_lt_one a (zero_lt_one.trans ha)
  have ha₀ := zero_lt_one.trans ha
  refine ⟨a*C,by positivity,?_⟩
  intro J hJ B hB
  obtain ⟨m,n,hs,hn⟩ := compress hJ (div_pos hB hc) hk
  obtain ⟨l,hl,hl'⟩ := exists_nat_pow_near (one_le_pow₀ (n := m) one_le_two) ha
  rw [pow_succ'] at hl'
  have h₂ := (h' l (2^m) (by rwa [one_mul]) hl'.le).1
  rw [hφ] at h₂
  refine ⟨l,n,?_,?_⟩
  · intro j hj
    have hwj := Q.positive j
    apply (hs j hj).trans
    apply (mul_le_mul (mul_le_mul_of_nonneg_left hl'.le (sq_nonneg J)) (h j)
      (profile.positive _).le (by positivity)).trans_eq
    ring
  · apply lt_of_le_of_lt _ hn
    calc
      _ = (B/c*J^2) * (c * (a^l * Q.w l)) := by field_simp
      _ ≤ (B/c*J^2) * (2^m * profile.w m) :=
        mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ = _ := by ring

theorem no_good_window (ha : 1 < a)
    (hφ : ∀ j : ℕ, φ (2^j) = 2^j * profile.w j)
    (hw : Window a Q φ) : ¬Q.Good a := by
  intro hg
  obtain ⟨Z,hZ,h⟩ := saturated ha hφ hw
  have ht : Tendsto (fun J : ℝ => J^2) atTop atTop :=
    tendsto_pow_atTop (by decide : 2 ≠ 0)
  obtain ⟨J,hJ,hcap⟩ := ((ht.eventually (eventually_ge_atTop (W 0))).and
    (hg.cap Z hZ.le zero_lt_one)).exists
  obtain ⟨l,n,hs,hn⟩ := h J hJ 1 zero_lt_one
  have he : (∑ j ∈ range n, min 1 (Z * J^2 * a^l * Q.w j)) = (n:ℝ) := by
    calc
      _ = ∑ _j ∈ range n, (1:ℝ) := sum_congr rfl fun j hj =>
        min_eq_left (hs j (mem_range.mp hj))
      _ = _ := by simp
  exact hn.not_ge (he.symm.trans_le (hcap l (range n)))

#print axioms saturated
#print axioms no_good_window

end Kirchhoff.Sharp.Plateau
