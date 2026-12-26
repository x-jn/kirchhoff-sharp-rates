module

public import Kirchhoff.Sharp.DilationBlock
public import Kirchhoff.Sharp.Window

@[expose] public section

/-!
# A dilation criterion for admissibility

Suppose the weight is positive and nondecreasing on the positive axis.
At one fixed dilation b > 1, assume the ratio eventually lies in a
fixed compact subinterval of (1,b). The admissibility test then holds
at every dilation a > 1, including those arbitrarily close to one.
-/

noncomputable section
namespace Kirchhoff.Sharp.Dilation

open Gevrey Set Filter

variable {a b d D X : ℝ} {φ : ℝ → ℝ}

private theorem choose (ha : 1 < a) (hb : 1 < b) (hD : 1 < D) (hDb : D < b) :
    ∃ k m : ℕ, 0 < k ∧ b ≤ a^k ∧ a^k ≤ b^m ∧ D^m < a^k := by
  have hD₀ := zero_lt_one.trans hD
  have ha₀ := zero_lt_one.trans ha
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt a hb
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (D^r) ((one_lt_div hD₀).mpr hDb)
  have hn₀ : 0 < n := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, pow_zero] at hn
    exact hn.not_ge (one_le_pow₀ hD.le)
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near (one_le_pow₀ (n := n) hb.le) ha
  refine ⟨k+1,n+r,Nat.succ_pos _,(le_self_pow₀ hb.le hn₀.ne').trans hk'.le,?_,?_⟩
  · rw [pow_succ,pow_add]
    exact mul_le_mul hk hr.le ha₀.le (by positivity)
  · rw [div_pow,lt_div_iff₀ (pow_pos hD₀ n)] at hn
    rw [pow_add,mul_comm]
    exact hn.trans hk'

private theorem iter_upper (hb : 1 < b) (hD : 0 < D) (hX : 0 < X)
    (hu : ∀ x ≥ X, φ (b*x) ≤ D * φ x) {x : ℝ} (hx : X ≤ x) (m : ℕ) :
    φ (b^m*x) ≤ D^m * φ x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',mul_assoc,pow_succ',mul_assoc]
    exact (hu _ (hx.trans (le_mul_of_one_le_left (hX.trans_le hx).le
      (one_le_pow₀ hb.le)))).trans (mul_le_mul_of_nonneg_left ih hD.le)

/-- Comparison at a bounded dilation also works when the smaller argument
is only bounded away from zero, below the threshold for the ratio bound. -/
theorem dominate (hb : 1 < b) (hD : 0 < D) (hX : 0 < X)
    (hp : ∀ x > 0, 0 < φ x) (hm : MonotoneOn φ (Ioi 0))
    (hu : ∀ x ≥ X, φ (b*x) ≤ D * φ x) {V : ℝ} (hV : 0 < V) (U : ℝ) :
    ∃ C > 0, ∀ x y : ℝ, 0 < x → V ≤ y → x ≤ U*y → φ x ≤ C * φ y := by
  obtain ⟨m,hb'⟩ := pow_unbounded_of_one_lt U hb
  let C := max 1 (φ X / φ V)
  have hC : 1 ≤ C := le_max_left _ _
  have hb₀ := zero_lt_one.trans hb
  have hC₀ := zero_lt_one.trans_le hC
  refine ⟨D^m * C, by positivity, ?_⟩
  intro x y hx hy hxy
  have hy₀ := hV.trans_le hy
  have hy' : X ≤ max X y := le_max_left _ _
  have hφ : φ (max X y) ≤ C * φ y := by
    rcases le_total X y with h | h
    · rw [max_eq_right h]
      exact le_mul_of_one_le_left (hp _ hy₀).le hC
    · rw [max_eq_left h]
      exact ((div_le_iff₀ (hp _ hV)).mp (le_max_right _ _ : φ X / φ V ≤ C)).trans
        (mul_le_mul_of_nonneg_left (hm hV hy₀ hy) hC₀.le)
  have hxy' := hxy.trans (mul_le_mul hb'.le (le_max_right X y) hy₀.le (by positivity))
  rw [mul_assoc]
  exact (hm hx (hx.trans_le hxy') hxy').trans
    ((iter_upper hb hD hX hu hy' m).trans (mul_le_mul_of_nonneg_left hφ (by positivity)))

/-- Extend comparison at one sample per generation to an arbitrary
multiplicative window. No lower dilation bound is needed here. -/
theorem window {L : Shift} {A q : ℝ} (ha : 1 < a) (hb : 1 < b) (hD : 0 < D)
    (hX : 0 < X) (hp : ∀ x > 0, 0 < φ x) (hm : MonotoneOn φ (Ioi 0))
    (hu : ∀ x ≥ X, φ (b*x) ≤ D * φ x) (hA : 0 < A) (hq : 0 < q)
    (hs : ∀ j : ℕ, φ (X*a^j) ≤ A * (a^j * L.w j) ∧
      A * (a^j * L.w j) ≤ q * φ (X*a^j)) :
    Window a L φ := by
  intro V hV U hU
  obtain ⟨F,hF,hf⟩ := dominate hb hD hX hp hm hu hV (X/V)
  obtain ⟨G,hG,hg⟩ := dominate hb hD hX hp hm hu hX (U/X)
  refine ⟨A / (q*F),by positivity,G*A,by positivity,?_⟩
  intro j x hx hx'
  have h₁ : V ≤ x := (le_mul_of_one_le_right hV.le (one_le_pow₀ ha.le)).trans hx
  have hx₀ := hV.trans_le h₁
  have h₂ : X ≤ X*a^j := le_mul_of_one_le_right hX.le (one_le_pow₀ ha.le)
  constructor
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < q*F)]
    have hbound : X*a^j ≤ X/V*x := by
      apply le_trans _ (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ X/V))
      exact le_of_eq (by field_simp)
    apply ((hs j).2.trans (mul_le_mul_of_nonneg_left
      (hf _ _ (hX.trans_le h₂) h₁ hbound) hq.le)).trans_eq
    ring
  · rw [mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left (hs j).1 hG.le)
    exact hg _ _ hx₀ h₂ (hx'.trans_eq (by field_simp))

/-- A ratio bound at b gives a good profile at any prescribed a > 1. -/
theorem schedule (ha : 1 < a) (hb : 1 < b) (hd : 1 < d) (hD : D < b)
    (hX : 0 < X) (hp : ∀ x > 0, 0 < φ x) (hm : MonotoneOn φ (Ioi 0))
    (hr : ∀ x ≥ X, d * φ x ≤ φ (b*x) ∧ φ (b*x) ≤ D * φ x) :
    ∃ L : Shift, L.Good a ∧ Window a L φ ∧
      ∃ R < 1, ∀ j, L.w (j+1) ≤ L.w j * R := by
  have hdD := le_of_mul_le_mul_right ((hr X le_rfl).1.trans (hr X le_rfl).2) (hp _ hX)
  have hD₀ := (zero_lt_one.trans hd).trans_le hdD
  have ha₀ := zero_lt_one.trans ha
  obtain ⟨k,m,hk,h₁,h₂,h₃⟩ := choose ha hb (hd.trans_le hdD) hD
  let S (j : ℕ) := φ (X*a^j)
  have hS (j) : 0 < S j := hp _ (by positivity)
  have hmono : Monotone S := fun i j hij => hm (show 0 < X*a^i by positivity)
    (show 0 < X*a^j by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ ha.le hij) hX.le)
  have hu (x) (hx : X ≤ x) := (hr x hx).2
  have hblock (j) : d * S j ≤ S (j+k) ∧ S (j+k) ≤ D^m * S j := by
    have hx : X ≤ X*a^j := le_mul_of_one_le_right hX.le (one_le_pow₀ ha.le)
    have hx₀ := hX.trans_le hx
    have hb₀ := zero_lt_one.trans hb
    unfold S
    rw [pow_add,← mul_assoc,mul_comm (X*a^j)]
    constructor
    · exact (hr _ hx).1.trans (hm (show 0 < b*(X*a^j) by positivity)
        (show 0 < a^k*(X*a^j) by positivity) (mul_le_mul_of_nonneg_right h₁ hx₀.le))
    · exact (hm (show 0 < a^k*(X*a^j) by positivity)
        (show 0 < b^m*(X*a^j) by positivity) (mul_le_mul_of_nonneg_right h₂ hx₀.le)).trans
          (iter_upper hb hD₀ hX hu hx m)
  obtain ⟨L,hL,⟨A,hA,hcmp⟩,hR⟩ :=
    shift_of_block ha hk hS hmono hd (pow_pos hD₀ m) h₃ hblock
  exact ⟨L,hL,window ha hb hD₀ hX hp hm hu hA (pow_pos hD₀ m) hcmp,hR⟩

theorem admissible (hb : 1 < b) (hd : 1 < d) (hD : D < b)
    (hX : 0 < X) (hp : ∀ x > 0, 0 < φ x) (hm : MonotoneOn φ (Ioi 0))
    (hr : ∀ x ≥ X, d * φ x ≤ φ (b*x) ∧ φ (b*x) ≤ D * φ x) :
    Admissible φ := by
  intro a ha
  obtain ⟨L,hL,hW,_⟩ := schedule ha hb hd hD hX hp hm hr
  exact ⟨L,hL,hW⟩

/-- If all conditions are eventual, change the low frequencies by extending
the first admissible value constantly to the left. -/
theorem cutoff (hb : 1 < b) (hd : 1 < d) (hD : D < b)
    (hX : 0 < X) (hp : 0 < φ X) (hm : MonotoneOn φ (Ici X))
    (hr : ∀ x ≥ X, d * φ x ≤ φ (b*x) ∧ φ (b*x) ≤ D * φ x) :
    Admissible (fun x => φ (max X x)) ∧ (fun x => φ (max X x)) =ᶠ[atTop] φ := by
  constructor
  · refine admissible hb hd hD hX ?_ ?_ ?_
    · intro x _
      exact hp.trans_le (hm le_rfl (le_max_left _ _) (le_max_left _ _))
    · intro x _ y _ hxy
      exact hm (le_max_left _ _) (le_max_left _ _) (max_le_max le_rfl hxy)
    · intro x hx
      have hbx := hx.trans (le_mul_of_one_le_left (hX.trans_le hx).le hb.le)
      simpa only [max_eq_right hx,max_eq_right hbx] using hr x hx
  · filter_upwards [eventually_ge_atTop X] with x hx using congrArg φ (max_eq_right hx)

#print axioms shift_of_block
#print axioms schedule
#print axioms admissible
#print axioms cutoff

end Kirchhoff.Sharp.Dilation
