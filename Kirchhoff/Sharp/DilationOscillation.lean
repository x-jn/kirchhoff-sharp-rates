module

public import Kirchhoff.Sharp.DilationExamples
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# An example outside regular variation up to bounded factors

Choose two distinct allowed ratios on successive dyadic blocks of indices.
The resulting weight cannot be comparable to a function having a limit
for its dilation ratio at the given base.
-/

noncomputable section
namespace Kirchhoff.Sharp.Dilation

open Real Filter Set Finset
open scoped Topology

variable {b p D q : ℝ} {ψ : ℝ → ℝ}

def alternating (p D : ℝ) (j : ℕ) :=
  if Nat.log 2 j % 2 = 0 then p else D

theorem alternating_mem (hpD : p ≤ D) (j : ℕ) :
    p ≤ alternating p D j ∧ alternating p D j ≤ D := by
  unfold alternating
  split
  · exact ⟨le_rfl,hpD⟩
  · exact ⟨hpD,le_rfl⟩

private theorem block (hb : 1 < b) (p D : ℝ) (e N n : ℕ) :
    ∃ k ≥ N, stairs b (alternating p D) (b^(k+n)) =
      (if e % 2 = 0 then p else D)^n * stairs b (alternating p D) (b^k) := by
  let s := 2*(N+n)+e
  let k := 2^s
  have hlarge : s < k := Nat.lt_two_pow_self
  have hN : N ≤ k := by unfold s at hlarge; omega
  have hn : n ≤ k := by unfold s at hlarge; omega
  have he : s % 2 = e % 2 := by unfold s; omega
  have hr (i) (hi : i < n) : alternating p D (k+i) = if e % 2 = 0 then p else D := by
    have h₀ : 2^s ≤ k+i := Nat.le_add_right k i
    have h₁ : k+i < 2^(s+1) := by rw [pow_succ]; change k+i < k*2; omega
    rw [alternating,Nat.log_eq_of_pow_le_of_lt_pow h₀ h₁,he]
  refine ⟨k,hN,?_⟩
  suffices ∀ m ≤ n, stairs b (alternating p D) (b^(k+m)) =
      (if e % 2 = 0 then p else D)^m * stairs b (alternating p D) (b^k) from this _ le_rfl
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_succ, pow_succ' b (k+m),stairs_step hb _ (one_le_pow₀ hb.le),log_pow,
      mul_div_cancel_right₀ _ (log_pos hb).ne',Nat.floor_natCast,hr m hm,
      ih (Nat.le_of_succ_le hm),pow_succ,mul_right_comm]

private theorem power_gap {x y c C S : ℝ} {n : ℕ} (hx : 0 < x)
    (hc : 0 < c) (hs : 0 < S) (h : C / c < (y / x)^n)
    (h' : y^n * (c*S) ≤ x^n * (C*S)) : False := by
  rw [div_pow,div_lt_div_iff₀ hc (pow_pos hx n)] at h
  have h₀ := mul_lt_mul_of_pos_right h hs
  linarith only [h₀,h']

theorem not_comparable (hb : 1 < b) (hp : 1 < p) (hpD : p < D)
    (ht : Tendsto (fun x => ψ (b*x) / ψ x) atTop (𝓝 q)) :
    ¬Comparable atTop ψ (stairs b (alternating p D)) := by
  rintro ⟨c,hc,C,_,h⟩
  let S (k : ℕ) := stairs b (alternating p D) (b^k)
  let P (k : ℕ) := ψ (b^k)
  have hpow := tendsto_pow_atTop_atTop_of_one_lt hb
  have hS (k) : 0 < S k := prod_pos fun j _ =>
    (zero_lt_one.trans hp).trans_le (alternating_mem hpD.le j).1
  have hcmp : ∀ᶠ k in atTop, c * S k ≤ P k ∧ P k ≤ C * S k := hpow.eventually h
  have hratio : Tendsto (fun k => P (k+1) / P k) atTop (𝓝 q) := by
    simpa only [P, Function.comp_def, pow_succ'] using ht.comp hpow
  rcases lt_or_ge p q with hq | hq
  · obtain ⟨z,hz,hz'⟩ := exists_between hq
    have hp₀ := zero_lt_one.trans hp
    have hz₀ := hp₀.trans hz
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hcmp.and (hratio.eventually (eventually_gt_nhds hz')))
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (C/c) ((one_lt_div hp₀).mpr hz)
    obtain ⟨k,hk,hk'⟩ := block hb p D 0 N n
    have hstep (m : ℕ) : z^m * (c*S k) ≤ P (k+m) := by
      induction m with
      | zero => simpa only [pow_zero,one_mul,Nat.add_zero] using (hN k hk).1.1
      | succ m ih =>
        obtain ⟨h₁,h₂⟩ := hN _ (hk.trans (Nat.le_add_right k m))
        have h₃ := (mul_pos hc (hS _)).trans_le h₁.1
        rw [pow_succ',mul_assoc,Nat.add_succ]
        exact (mul_le_mul_of_nonneg_left ih hz₀.le).trans ((lt_div_iff₀ h₃).mp h₂).le
    have he : S (k+n) = p^n * S k := by simpa [S] using hk'
    apply power_gap hp₀ hc (hS k) hn
    apply ((hstep n).trans (hN _ (hk.trans (Nat.le_add_right k n))).1.2).trans_eq
    rw [he]; ring
  · obtain ⟨z,hz,hz'⟩ := exists_between hpD
    have hz₀ := (zero_lt_one.trans hp).trans hz
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      (hcmp.and (hratio.eventually_lt_const (hq.trans_lt hz)))
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (C/c) ((one_lt_div hz₀).mpr hz')
    obtain ⟨k,hk,hk'⟩ := block hb p D 1 N n
    have hstep (m : ℕ) : P (k+m) ≤ z^m * (C*S k) := by
      induction m with
      | zero => simpa only [pow_zero,one_mul,Nat.add_zero] using (hN k hk).1.2
      | succ m ih =>
        obtain ⟨h₁,h₂⟩ := hN _ (hk.trans (Nat.le_add_right k m))
        have h₃ := (mul_pos hc (hS _)).trans_le h₁.1
        rw [pow_succ',mul_assoc,Nat.add_succ]
        exact ((div_lt_iff₀ h₃).mp h₂).le.trans (mul_le_mul_of_nonneg_left ih hz₀.le)
    have he : S (k+n) = D^n * S k := by simpa [S] using hk'
    apply power_gap hz₀ hc (hS k) hn
    apply le_trans _ ((hN _ (hk.trans (Nat.le_add_right k n))).1.1.trans (hstep n))
    rw [he]; exact le_of_eq (by ring)

#print axioms not_comparable

end Kirchhoff.Sharp.Dilation
