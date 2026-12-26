module

public import Kirchhoff.Gevrey.ScaleExtract
public import Kirchhoff.Gevrey.ScaleTime
public import Kirchhoff.Analysis.Rate
public import Kirchhoff.Sharp.Clock
public import Kirchhoff.Cascade.Slots

@[expose] public section

/-!
# Physical growth on every interval of the limiting partition

The packet from the timed extraction carries the energy used below.
Both powers of the Dirichlet operator are taken in the original physical
units. The proof uses Jianuo Xu's packet estimates in Analysis/Rate,
4b330a2d82b80b1d2d35148af923ff28271aed96 (CC BY 4.0).
-/

noncomputable section
namespace Kirchhoff.Gevrey.Scale

open Real Set Filter
open Duration (generation)
open Terminal (packet)
open FixedTerminal (Approximation)
open Cascade.Trial.ArcTable (fixedLower fixedUpper)
open scoped Topology

variable {L : Shift} {a R l u β E f g : ℝ} {J W : ℕ} {d : ℕ → ℝ}
  {P : Approximation β E} {w : P.Trajectory}

theorem Timed.mass (h : Timed w d) {t : ℝ} (ht : t ∈ Ico 0 w.T) :
    E / 2 ≤ ∑ n ∈ packet P.slot (generation d t), (w.x t n ^ 2 + w.v t n ^ 2) ∧
      (∑ n ∈ packet P.slot (generation d t), (w.x t n ^ 2 + w.v t n ^ 2)) ≤ 4 := by
  have hx := w.solution.rapidX.square.summable ht
  have hv := w.solution.rapidV.square.summable ht
  have he := w.energy t ht
  constructor
  · have hm := Escape.active_of_passive P.hβ P.hE
      (show (0:ℝ) ∈ Icc 0 (β/2) from ⟨le_rfl, (half_pos P.hβ.1).le⟩)
      (show (0:ℝ) ≤ 0 from le_rfl) hx hv
      (by simpa [modalEnergy, modalStrain] using he) P.square P.small (h.passive _ ht)
    linarith only [hm]
  · rw [Finset.sum_add_distrib]
    apply (add_le_add (hx.sum_le_tsum _ (fun _ _ => sq_nonneg _))
      (hv.sum_le_tsum _ (fun _ _ => sq_nonneg _))).trans
    change modalStrain w.x t + modalStrain w.v t ≤ 4
    have h₁ := Approximation.strain_nonneg w.x t
    have h₂ := Approximation.strain_nonneg w.v t
    unfold modalEnergy at he
    nlinarith only [he, P.hE.2, mul_nonneg P.hβ.1.le h₁, h₂,
      sq_nonneg (modalStrain w.x t - 1)]

private theorem envelope (P : Approximation β E) (p : ℝ) :
    Summable (fun n => freq n ^ p * P.A n ^ 2) := by
  apply Rate.envelope
  intro k
  have hA : Summable P.A := by simpa using P.rapid 0
  apply Summable.of_nonneg_of_le _ _ ((P.rapid k).mul_right (∑' n, P.A n))
  · intro n
    unfold freq
    positivity
  · intro n
    have hn := hA.le_tsum n (fun j _ => P.nonneg j)
    have hw : 0 ≤ freq n ^ k := by unfold freq; positivity
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hn (mul_nonneg hw (P.nonneg n))

/-- One physical wave and one partition for all positive real orders. -/
theorem Timed.moments (h : Timed w d) (ha : 1 < a) (hR : 0 < R)
    (hf : 0 < f) (hg' : 0 < g)
    (hfreq : ∀ j n, n ∈ packet P.slot j → f * (R * a^j) ≤ freq n ∧ freq n ≤ g * (R * a^j)) :
    ∀ σ : ℝ, 0 < σ → ∃ c > 0, ∃ C > 0, ∀ t ∈ Ico 0 w.endTime,
      c * (a ^ generation d (t / √β)) ^ (4 * σ) ≤ Sharp.Z σ w.wave t ∧
      Sharp.Z σ w.wave t ≤ C * (a ^ generation d (t / √β)) ^ (4 * σ) := by
  intro σ hσ
  let p := 4 * σ
  have hp : 0 < p := by unfold p; positivity
  have ha' := zero_lt_one.trans ha
  have hm := mul_pos (Rate.lower_pos P.hβ.1) (half_pos P.hE.1)
  have hM := mul_pos (Rate.upper_pos P.hβ.1) (show (0:ℝ) < 4 by norm_num)
  let S := 2 * Rate.upper β * ∑' n, freq n ^ p * P.A n ^ 2
  have hS : 0 ≤ S := mul_nonneg (by have := Rate.upper_pos P.hβ.1; positivity)
    (tsum_nonneg fun n => by unfold freq; positivity)
  refine ⟨Rate.lower β * (E/2) * (f / R⁻¹)^p, by positivity,
    (g / R⁻¹)^p * (Rate.upper β * 4) + S / (R⁻¹ * R)^p, by positivity, ?_⟩
  intro t ht
  have ht' : t / √β ∈ Ico 0 w.T := Rescale.time_mem P.hβ.1 ht
  let j := generation d (t / √β)
  have hr : R ≤ R * a^j := le_mul_of_one_le_right hR.le (one_le_pow₀ ha.le)
  have hh := Rate.packet_moment (t := t) P.hβ.1 hp.le (hR.trans_le hr) hf hg' (hfreq j)
    (h.mass ht') (h.passive _ ht') (envelope P p)
  rw [Sharp.Z, FixedTerminal.Approximation.Trajectory.wave, Rate.spectral_eq w.modes ht σ]
  exact Rate.compare_moment (inv_pos.mpr hR) (inv_pos.mpr hR) hR hr hf hg' hp.le hm hM hS
    (q := a^j) (by simp [hR.ne']) hh.2

/-- The rescaling multiplies every time increment, including both end intervals,
by the same positive number. -/
theorem Timed.bands (h : Timed w d) (ha : 1 < a) (hL : L.Square a)
    (hg : 1 < a * L.d) (hJ : 1 ≤ J) (hR : 0 < R)
    (hl : 0 < l) (hu : 0 < u) (hf : 0 < f) (hg' : 0 < g)
    (hlo : P.lo = fixedLower (H a L J) a R l)
    (hhi : P.hi = fixedUpper (H a L J) W a R u)
    (hfreq : ∀ j n, n ∈ packet P.slot j → f * (R * a^j) ≤ freq n ∧ freq n ≤ g * (R * a^j)) :
    Sharp.Bands a L.w w.endTime w.wave (fun j => √β * d j)
      (fun t => generation d (t / √β)) := by
  have hd := h.bounds
  rw [hlo, hhi] at hd
  have ha' := zero_lt_one.trans ha
  have hJ' : 0 < J := hJ
  have hb := Real.sqrt_pos.mpr P.hβ.1
  let c := √β * timeLo J R l
  let C := √β * timeHi J W a R u
  have hc : 0 < c := mul_pos hb (by unfold timeLo; positivity)
  have hC : 0 < C := mul_pos hb (by unfold timeHi; positivity)
  have hlen (j : ℕ) : c * L.w j ≤ √β * d j ∧ √β * d j ≤ C * L.w j := by
    obtain ⟨h₁,h₂⟩ := time_envelopes ha hL hg hJ hR hl hu W j
    dsimp only [c,C]
    rw [mul_assoc, mul_assoc √β (timeHi _ _ _ _ _)]
    exact ⟨mul_le_mul_of_nonneg_left (h₁.trans (hd j).1) hb.le,
      mul_le_mul_of_nonneg_left ((hd j).2.trans h₂) hb.le⟩
  have hpos (j : ℕ) := (mul_pos hc (L.positive j)).trans_le (hlen j).1
  have hsum : HasSum (fun j => √β * d j) w.endTime := by
    change HasSum _ (√β * w.T)
    rw [h.terminal]
    exact h.sum.hasSum.mul_left _
  have hD : 0 < L.d := pos_of_mul_pos_right (zero_lt_one.trans hg) ha'.le
  refine ⟨hpos, hsum, ⟨c,hc,C,hC,hlen⟩, ?_, ?_, ⟨c*L.d, mul_pos hc hD, C, hC, ?_⟩,
    h.moments ha hR hf hg' hfreq⟩
  · intro t ht
    have ht' : t / √β ∈ Ico 0 (∑' j, d j) := by
      rw [← h.terminal]
      exact Rescale.time_mem P.hβ.1 ht
    obtain ⟨h₁,h₂⟩ := Duration.generation_mem h.sum ht'
    simp only [Duration.start, ← Finset.mul_sum, mem_Ico]
    exact ⟨by simpa only [Duration.start, mul_comm _ (√β)] using (le_div_iff₀ hb).mp h₁,
      by simpa only [Duration.start, mul_comm _ (√β)] using (div_lt_iff₀ hb).mp h₂⟩
  · have hp (j : ℕ) : 0 < d j := pos_of_mul_pos_right (hpos j) hb.le
    have hlim := Duration.tendsto_generation hp h.sum
    rw [← h.terminal] at hlim
    exact hlim.comp (Rescale.time_tendsto P.hβ.1 _)
  · exact fun _ _ ht => Sharp.tail_bounds ha hL hsum hc hC hlen ht

#print axioms Timed.mass
#print axioms Timed.moments
#print axioms Timed.bands

end Kirchhoff.Gevrey.Scale
