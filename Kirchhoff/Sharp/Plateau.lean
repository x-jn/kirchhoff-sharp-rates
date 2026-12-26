module

public import Kirchhoff.Gevrey.Shift
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-!
# A duration profile that violates the scalar cap test

The waits have lower ratio 3/2 and the durations are summable. The obstruction
concerns the cap estimate alone. Each long plateau contributes a large number
of terms above threshold at a much earlier generation.
-/

noncomputable section
namespace Kirchhoff.Sharp.Plateau

open Gevrey Finset Filter Real

def level : ℕ → ℕ
  | 0 => 1
  | n+1 => level n + 2 ^ level n + 11

def length (n : ℕ) : ℕ := 2 ^ (level n - n)

theorem level_min (n : ℕ) : 10*n ≤ level n := by
  induction n with
  | zero => simp [level]
  | succ n ih =>
    have h0 := Nat.zero_le (2 ^ level n)
    rw [level]
    omega

theorem level_mono : Monotone level := by
  apply monotone_nat_of_le_succ
  intro i
  have h0 := Nat.zero_le (2 ^ level i)
  rw [level]
  omega

theorem old {i n : ℕ} (h : i < n) : 5*n ≤ level n - length i := by
  cases n with
  | zero => omega
  | succ k =>
    have hb : length i ≤ 2 ^ level k :=
      Nat.pow_le_pow_right (by decide) ((Nat.sub_le _ _).trans (level_mono (by omega)))
    have := level_min k
    rw [level]
    omega

theorem length_scale (i : ℕ) :
    (length i : ℝ) * (1/2:ℝ)^level i = (1/2:ℝ)^i := by
  have hi : i ≤ level i := by have := level_min i; omega
  simp only [length, Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow, ← div_eq_mul_inv]
  rw [div_eq_iff (by positivity : (2:ℝ)^level i ≠ 0), ← div_eq_inv_mul,
    eq_div_iff (by positivity : (2:ℝ)^i ≠ 0), ← pow_add, Nat.sub_add_cancel hi]

def piece (i j : ℕ) := (1/2:ℝ)^level i * (3/4:ℝ)^(j - length i)

theorem positive (i j : ℕ) : 0 < piece i j := by unfold piece; positivity

theorem summable_piece (i : ℕ) :
    Summable (piece i) ∧ (∑' j, piece i j) ≤ 5 * (1/2:ℝ)^i := by
  have ht : Summable (fun j => piece i (j + length i)) := by
    simpa [piece] using (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4)
      (by norm_num)).mul_left ((1/2:ℝ)^level i)
  have hs := (summable_nat_add_iff (length i)).mp ht
  refine ⟨hs, ?_⟩
  have hleft : (∑ j ∈ range (length i), piece i j) = (1/2:ℝ)^i := by
    calc
      _ = ∑ _j ∈ range (length i), (1/2:ℝ)^level i := by
        apply sum_congr rfl
        intro j hj
        simp [piece, Nat.sub_eq_zero_of_le (mem_range.mp hj).le]
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, length_scale]
  have hh : (1/2:ℝ)^level i ≤ (1/2:ℝ)^i :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by have := level_min i; omega)
  rw [← hs.sum_add_tsum_nat_add (length i), hleft]
  simp only [piece, Nat.add_sub_cancel, tsum_mul_left,
    tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)]
  linarith only [hh]

def W (j : ℕ) := ∑' i, piece i j

theorem sums : (∀ j, Summable (fun i => piece i j)) ∧ Summable W := by
  have hp : Summable (fun p : ℕ × ℕ => piece p.1 p.2) := by
    apply (summable_prod_of_nonneg (fun p => (positive p.1 p.2).le)).mpr
    refine ⟨fun i => (summable_piece i).1, ?_⟩
    exact Summable.of_nonneg_of_le (fun i => tsum_nonneg (fun j => (positive i j).le))
      (fun i => (summable_piece i).2)
      ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left 5)
  exact (summable_prod_of_nonneg (f := fun p : ℕ × ℕ => piece p.2 p.1)
    (fun p => (positive p.2 p.1).le)).mp hp.prod_symm

theorem piece_le (i j : ℕ) : piece i j ≤ W j :=
  (sums.1 j).le_tsum i (fun k _ => (positive k j).le)

theorem W_pos (j : ℕ) : 0 < W j := (positive 0 j).trans_le (piece_le 0 j)

theorem W_step (j : ℕ) : W j * (3/4) ≤ W (j+1) := by
  unfold W
  rw [← tsum_mul_right]
  apply ((sums.1 j).mul_right (3/4)).tsum_le_tsum _ (sums.1 (j+1))
  intro i
  rw [piece, piece, mul_assoc, ← pow_succ]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity)

theorem W_decreasing : Antitone W := by
  intro i j hij
  apply (sums.1 j).tsum_le_tsum _ (sums.1 i)
  intro n
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le_sub_right hij _)) (by positivity)

def profile : Shift where
  w j := W j / W 0
  d := 3/4
  initial := div_self (W_pos 0).ne'
  positive j := div_pos (W_pos j) (W_pos 0)
  decreasing i j h := div_le_div_of_nonneg_right (W_decreasing h) (W_pos 0).le
  step j := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (W_step j) (W_pos 0).le
  sums := sums.2.div_const (W 0)

theorem piece_small (i n : ℕ) :
    piece i (level n) ≤ (1/2:ℝ)^i * (1/4:ℝ)^n := by
  have hi := level_min i
  by_cases h : i < n
  · have h1 : (1/2:ℝ)^level i ≤ (1/2:ℝ)^i :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h2 : (3/4:ℝ)^(level n - length i) ≤ (1/4:ℝ)^n := by
      apply (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num) (old h)).trans
      rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  · apply (mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ (1/2:ℝ)^level i)
      (pow_le_one₀ (n := level n - length i) (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num))).trans
    apply (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
      (by omega : i+2*n ≤ level i)).trans_eq
    rw [pow_add, pow_mul, show (1/2:ℝ)^2 = 1/4 by norm_num]

theorem W_small (n : ℕ) : W (level n) ≤ 2 * (1/4:ℝ)^n := by
  have hs := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right
    ((1/4:ℝ)^n)
  apply ((sums.1 (level n)).tsum_le_tsum (fun i => piece_small i n) hs).trans_eq
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
  norm_num

theorem heavy {n j : ℕ} (hj : j < length n) :
    1 ≤ (2:ℝ)^level n * W j := by
  have h : (1/2:ℝ)^level n ≤ W j := by
    simpa [piece, Nat.sub_eq_zero_of_le hj.le] using piece_le n j
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 2^level n))
  rw [← mul_pow, show (2:ℝ)*(1/2)=1 by norm_num, one_pow]

/-- For any sufficiently large fixed J, the number of saturated
summands can exceed an arbitrary multiple of the normalizing scale. -/
theorem unbounded {J : ℝ} (hJ : W 0 ≤ J^2) {B : ℝ} (hB : 0 < B) :
    ∃ l : ℕ, ∃ s : Finset ℕ,
      (∀ j ∈ s, 1 ≤ J^2 * 2^l * profile.w j) ∧
      B * (J^2 * 2^l * profile.w l) < s.card := by
  have h0 := W_pos 0
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (B * J^2 * 2)
  rw [mul_zero] at ht
  obtain ⟨n, hn⟩ := (ht.eventually_lt_const h0).exists
  refine ⟨level n, range (length n), ?_, ?_⟩
  · intro j hj
    change 1 ≤ J^2 * 2^level n * (W j / W 0)
    rw [← mul_div_assoc, le_div_iff₀ h0, one_mul, mul_assoc]
    exact hJ.trans (le_mul_of_one_le_right (sq_nonneg _) (heavy (mem_range.mp hj)))
  · rw [card_range]
    have hp : 0 < (1/2:ℝ)^n := by positivity
    apply lt_of_mul_lt_mul_right _ (by positivity : (0:ℝ) ≤ (1/2:ℝ)^level n)
    rw [length_scale]
    calc
      _ = B * J^2 * W (level n) / W 0 := by
        change B * (J^2 * 2^level n * (W (level n) / W 0)) * (1/2:ℝ)^level n = _
        rw [one_div, inv_pow]
        field_simp
      _ ≤ B * J^2 * (2 * (1/4:ℝ)^n) / W 0 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (W_small n) (by positivity)) h0.le
      _ < _ := by
        rw [div_lt_iff₀ h0, show (1/4:ℝ) = 1/2 * (1/2) by norm_num, mul_pow]
        linarith only [mul_lt_mul_of_pos_left hn hp]

/-- Every pointwise comparable profile violates the cap test. The same
finite sets work for all cost functions which equal one after saturation. -/
theorem violates {v : ℕ → ℝ} {c C J : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hl : ∀ j, c * profile.w j ≤ v j) (hu : ∀ j, v j ≤ C * profile.w j)
    (hJ : W 0 ≤ J^2) (F : ℝ → ℝ) (hF : ∀ x, 1 ≤ x → F x = 1) :
    ∃ l : ℕ, ∃ s : Finset ℕ,
      J^2 * 2^l * v l < ∑ j ∈ s, F (c⁻¹ * J^2 * 2^l * v j) := by
  obtain ⟨l,s,hh,hs⟩ := unbounded hJ hC
  refine ⟨l,s,?_⟩
  have he : (∑ j ∈ s, F (c⁻¹ * J^2 * 2^l * v j)) = (s.card:ℝ) := by
    calc
      _ = ∑ _j ∈ s, (1:ℝ) := by
        refine sum_congr rfl fun j hj => hF _ ((hh j hj).trans ?_)
        apply le_trans _ (mul_le_mul_of_nonneg_left (hl j) (by positivity : 0 ≤ c⁻¹ * J^2 * 2^l))
        exact le_of_eq (by field_simp)
      _ = _ := by simp
  rw [he]
  apply lt_of_le_of_lt _ hs
  apply (mul_le_mul_of_nonneg_left (hu l) (by positivity : 0 ≤ J^2 * 2^l)).trans_eq
  ring

theorem not_good_of_comparable {Q : Shift} {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hl : ∀ j, c * profile.w j ≤ Q.w j) (hu : ∀ j, Q.w j ≤ C * profile.w j) :
    ¬Q.Good 2 := by
  intro h
  have ht : Tendsto (fun J : ℝ => J^2) atTop atTop :=
    tendsto_pow_atTop (by decide : 2 ≠ 0)
  obtain ⟨J, hJ, hcap⟩ := ((ht.eventually (eventually_ge_atTop (W 0))).and
    (h.cap c⁻¹ (by positivity) zero_lt_one)).exists
  obtain ⟨l,s,hs⟩ := violates hc hC hl hu hJ (min 1) (fun _ hx => min_eq_left hx)
  exact (not_lt_of_ge (by simpa only [one_mul] using hcap l s)) hs

theorem not_good : ¬profile.Good 2 :=
  not_good_of_comparable zero_lt_one zero_lt_one
    (fun _ => by rw [one_mul]) (fun _ => by rw [one_mul])

theorem counterexample : ∃ L : Shift, 1 < (2:ℝ) * L.d ∧ ¬L.Good 2 :=
  ⟨profile, by change 1 < (2:ℝ)*(3/4); norm_num, not_good⟩

#print axioms unbounded
#print axioms violates
#print axioms not_good_of_comparable
#print axioms counterexample

end Kirchhoff.Sharp.Plateau
