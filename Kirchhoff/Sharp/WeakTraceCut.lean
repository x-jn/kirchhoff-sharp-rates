module

public import Kirchhoff.Sharp.WeakTrace

@[expose] public section

/-!
# Truncation at the critical moment

The energy omitted by a finite projection retains the whole nonlinear
interaction with the retained strain. Charging this omitted energy at
the cutoff frequency gives a quantity defined by finite sums alone.
At a full-energy limit with finite critical moment the charges remain
bounded as the cutoff increases.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter Finset Escape Necessary
open scoped Topology

/-- Finiteness of the critical first moment of the modal energies.
This is the spectral condition at σ = 1/4 in the notation for Z. -/
def Critical (p q : ℕ → ℝ) : Prop :=
  Summable (fun n => freq n * (p n^2 + q n^2))

namespace Truncation

variable {N n : ℕ} {X : Flow} {T t E : ℝ} {p q : ℕ → ℝ}

def S (N : ℕ) (p : ℕ → ℝ) := ∑ i ∈ range N, p i^2

def H (N : ℕ) (E : ℝ) (p q : ℕ → ℝ) := E - cutEnergy 1 p q (range N)

def D (N : ℕ) (p q : ℕ → ℝ) (n : ℕ) := q n^2 + (1+S N p) * p n^2

def low (N : ℕ) (p q : ℕ → ℝ) := ∑ n ∈ range N, freq n * D N p q n

def cost (N : ℕ) (E : ℝ) (p q : ℕ → ℝ) := low N p q + N * H N E p q

def x (X : Flow) (t : ℝ) (n : ℕ) := freq n * X.q n t

def v (X : Flow) (t : ℝ) (n : ℕ) := X.p n t

def U (X : Flow) (N : ℕ) (t : ℝ) := cost N X.E (x X t) (v X t)

def mode (X : Flow) (N n : ℕ) (t : ℝ) := D N (x X t) (v X t) n

def Compatible (X : Flow) (T : ℝ) : Prop :=
  ∀ t ∈ Ico 0 T, HasSum (fun n => x X t n^2) (X.c t - 1)

theorem S_nonneg (N : ℕ) (p : ℕ → ℝ) : 0 ≤ S N p := sum_nonneg fun _ _ => sq_nonneg _

theorem D_lower (N : ℕ) (p q : ℕ → ℝ) (n : ℕ) : p n^2 + q n^2 ≤ D N p q n := by
  unfold D
  linarith only [mul_nonneg (S_nonneg N p) (sq_nonneg (p n))]

theorem D_nonneg (N : ℕ) (p q : ℕ → ℝ) (n : ℕ) : 0 ≤ D N p q n :=
  (add_nonneg (sq_nonneg _) (sq_nonneg _)).trans (D_lower N p q n)

theorem low_nonneg (N : ℕ) (p q : ℕ → ℝ) : 0 ≤ low N p q :=
  sum_nonneg fun i _ => mul_nonneg (freq_pos i).le (D_nonneg ..)

theorem S_le (hs : Compatible X T) (ht : t ∈ Ico 0 T) (N : ℕ) :
    S N (x X t) ≤ X.c t - 1 :=
  ((hs t ht).summable.sum_le_tsum (range N) (fun _ _ => sq_nonneg _)).trans_eq (hs t ht).tsum_eq

theorem strain_tail_le (h : X.Valid T) (hs : Compatible X T) (ht : t ∈ Ico 0 T) (N : ℕ) :
    X.c t - (1+S N (x X t)) ≤ H N X.E (x X t) (v X t) := by
  have hq : Summable (fun n => v X t n ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun _ =>
      le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))) (h.energy t ht).summable
  have hs' := hs t ht
  have hv := hq.sum_le_tsum (range N) (fun _ _ => sq_nonneg _)
  have hb : HasSum (fun i => v X t i^2 + x X t i^2) (X.E - (X.c t - 1)^2 / 2) := by
    simpa only [v,x,mul_pow, Flow.e] using h.energy t ht
  have hq' := hb.unique (hq.hasSum.add hs')
  have hc := pow_le_pow_left₀ (S_nonneg N (x X t)) (S_le hs ht N) 2
  unfold H cutEnergy
  change X.c t - (1 + S N (x X t)) ≤ X.E -
    ((∑ i ∈ range N, v X t i ^ 2) + 1 * S N (x X t) + S N (x X t)^2 / 2)
  linarith only [hv,hq',hc]

theorem H_nonneg (h : X.Valid T) (hs : Compatible X T) (ht : t ∈ Ico 0 T) (N : ℕ) :
    0 ≤ H N X.E (x X t) (v X t) :=
  le_trans (by linarith only [S_le hs ht N]) (strain_tail_le h hs ht N)

theorem U_nonneg (h : X.Valid T) (hs : Compatible X T) (ht : t ∈ Ico 0 T) (N : ℕ) :
    0 ≤ U X N t :=
  add_nonneg (low_nonneg ..) (mul_nonneg (Nat.cast_nonneg _) (H_nonneg h hs ht N))

theorem mode_bounds (h : X.Valid T) (hs : Compatible X T) (ht : t ∈ Ico 0 T) (N n : ℕ) :
    X.e n t ≤ mode X N n t ∧ mode X N n t ≤ X.C * X.e n t := by
  have he : X.e n t = x X t n^2 + v X t n^2 := by rw [x,v,Flow.e,mul_pow,add_comm]
  rw [he]
  refine ⟨D_lower ..,?_⟩
  have hc : 1 + S N (x X t) ≤ X.C := by linarith only [S_le hs ht N,h.upper _ ht]
  unfold mode D
  linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (x X t n)),
    le_mul_of_one_le_left (sq_nonneg (v X t n)) h.C_ge]

theorem cost_bound (hp : Summable (fun n => p n^2)) (hq : Summable (fun n => q n^2))
    (he : phaseEnergy 1 p q = E) (hc : Critical p q) (N : ℕ) :
    cost N E p q ≤ (2+E) * ∑' n, freq n * (p n^2 + q n^2) := by
  let F := range N
  let g := fun n => freq n * (p n^2 + q n^2)
  have hs := hp.sum_le_tsum F (fun _ _ => sq_nonneg _)
  have hv : 0 ≤ ∑' n, q n^2 := tsum_nonneg fun _ => sq_nonneg _
  have hp₀ : 0 ≤ ∑' n, p n^2 := tsum_nonneg fun _ => sq_nonneg _
  have hsum : 0 ≤ E ∧ S N p ≤ E := by
    unfold phaseEnergy at he
    change S N p ≤ _ at hs
    constructor <;> linarith only [he,hs,hv,hp₀,sq_nonneg (∑' n, p n^2)]
  have hK : 0 ≤ 2+E := by linarith only [hsum.1]
  have hl : low N p q ≤ (2+E) * ∑ n ∈ F, g n := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro n _
    have hD : D N p q n ≤ (2+E) * (p n^2 + q n^2) := by
      unfold D
      linarith only [mul_le_mul_of_nonneg_right hsum.2 (sq_nonneg (p n)),
        sq_nonneg (p n),sq_nonneg (q n),mul_nonneg hsum.1 (sq_nonneg (q n))]
    rw [show (2+E) * g n = freq n * ((2+E) * (p n^2 + q n^2)) by unfold g; ring]
    exact mul_le_mul_of_nonneg_left hD (freq_pos n).le
  have hH : H N E p q ≤ (2+E) * tailMass p q F := by
    have hh := (cut_estimate one_pos hp hq F).2
    rw [he,div_one,one_add_one_eq_two] at hh
    exact hh
  have hg : Summable g := hc
  let A := (↑F : Set ℕ)ᶜ
  have htail : N * tailMass p q F ≤ ∑' n : A, g n := by
    have ha := (hp.add hq).subtype (· ∈ A)
    have hb := hg.subtype (· ∈ A)
    unfold tailMass
    rw [← tsum_mul_left]
    apply (ha.mul_left (N:ℝ)).tsum_le_tsum _ hb
    intro n
    have hn : N ≤ n.val := le_of_not_gt fun ht => n.property (mem_range.mpr ht)
    have hf : (N:ℝ) ≤ freq n := (Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one)
    exact mul_le_mul_of_nonneg_right hf (add_nonneg (sq_nonneg _) (sq_nonneg _))
  unfold cost
  rw [← hg.sum_add_tsum_compl (s := F), mul_add]
  refine add_le_add hl ((mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _)).trans ?_)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left htail hK

theorem cost_tendsto {ι : Type*} {l : Filter ι} {a b : ι → ℕ → ℝ}
    (hp : ∀ n, Tendsto (fun i => a i n) l (𝓝 (p n)))
    (hq : ∀ n, Tendsto (fun i => b i n) l (𝓝 (q n))) (E : ℝ) (N : ℕ) :
    Tendsto (fun i => cost N E (a i) (b i)) l (𝓝 (cost N E p q)) := by
  have hs := tendsto_finsetSum (range N) fun n _ => (hp n).pow 2
  have hv := tendsto_finsetSum (range N) fun n _ => (hq n).pow 2
  have hH := ((hv.add (hs.const_mul 1)).add ((hs.pow 2).div_const 2)).const_sub E
  have hl : Tendsto (fun i => low N (a i) (b i)) l (𝓝 (low N p q)) := by
    exact tendsto_finsetSum (range N) fun n _ =>
      (((hq n).pow 2).add ((hs.const_add 1).mul ((hp n).pow 2))).const_mul (freq n)
  exact hl.add (hH.const_mul (N:ℝ))

end Truncation
end Kirchhoff.Sharp

#print axioms Kirchhoff.Sharp.Truncation.cost_bound
#print axioms Kirchhoff.Sharp.Truncation.cost_tendsto
