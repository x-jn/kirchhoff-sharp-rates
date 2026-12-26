module

public import Kirchhoff.Sharp.Data
public import Kirchhoff.Sharp.Asymptotic
public import Kirchhoff.Gevrey.ShiftComparePreserve

@[expose] public section

/-!
# Exact thresholds on the smooth orbit and at a separate trace

The set of admissible radii is primary. The real supremum represents a
finite radius once nonemptiness and boundedness have been established.
The critical radius may belong to the set or be excluded. The smooth
flow preserves the entire set, including its endpoint when present.
-/

noncomputable section
namespace Kirchhoff.Sharp

open Real Set Filter

/-- Nonnegative radii for which the actual weighted series converges. -/
def radii (φ : ℝ → ℝ) (f g : ℝ → ℝ) : Set ℝ :=
  {r : ℝ | 0 ≤ r ∧ Data φ r f g}

/-- The finite-radius convention. Use `radii` for an unbounded or empty set. -/
def radius (φ : ℝ → ℝ) (f g : ℝ → ℝ) := sSup (radii φ f g)

/-- The two testing radii are external parameters, so the same pair can
be used for the initial state, all smooth times and the terminal state. -/
def Threshold (φ : ℝ → ℝ) (r R : ℝ) (f g : ℝ → ℝ) : Prop :=
  Data φ r f g ∧ (∀ t ≥ R, ¬ Data φ t f g) ∧
  r ≤ radius φ f g ∧ radius φ f g ≤ R

/-- Strict comparison at the actual Dirichlet frequencies. -/
def StrictlyWeaker (ψ φ : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ψ (freq n) ≤ ε * φ (freq n)

/-- The two strict sides of the critical power and logarithmic order. -/
def OrderThreshold (γ b : ℝ) (f g : ℝ → ℝ) : Prop :=
  (∀ δ d : ℝ, δ < γ ∨ δ = γ ∧ d < b →
    ∀ t : ℝ, 0 < t → Data (weight δ d) t f g) ∧
  (∀ δ d : ℝ, γ < δ ∨ γ = δ ∧ b < d →
    ∀ t : ℝ, 0 < t → ¬ Data (weight δ d) t f g)

/-- All positive Gevrey orders on the strict sides of the critical order. -/
def GevreyThreshold (s : ℝ) (f g : ℝ → ℝ) : Prop :=
  (∀ s' : ℝ, s < s' → ∀ t : ℝ, 0 < t → GevreyData s' t f g) ∧
  (∀ s' : ℝ, 0 < s' → s' < s → ∀ t : ℝ, 0 < t → ¬ GevreyData s' t f g)

variable {φ ψ f g : ℝ → ℝ} {r R t γ b δ d s : ℝ}

theorem Data.of_eventually_le (h : Data φ r f g)
    (hle : ∀ᶠ n : ℕ in atTop, t * ψ (freq n) ≤ r * φ (freq n)) :
    Data ψ t f g := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hle
  unfold Data at h ⊢
  apply (summable_nat_add_iff N).mp
  apply Summable.of_nonneg_of_le (fun n => by positivity) _ ((summable_nat_add_iff N).mpr h)
  intro n
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Real.exp_le_exp.mpr
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hN (n+N) (Nat.le_add_left ..)) (by norm_num)

theorem Data.of_le_radius (h : Data φ r f g) (hle : t ≤ r)
    (hφ : ∀ᶠ n : ℕ in atTop, 0 ≤ φ (freq n)) : Data φ t f g :=
  h.of_eventually_le (hφ.mono fun _ hn => mul_le_mul_of_nonneg_right hle hn)

theorem Data.of_weaker (h : Data φ r f g) (hr : 0 < r) (hψ : StrictlyWeaker ψ φ)
    (ht : 0 < t) : Data ψ t f g := by
  apply h.of_eventually_le
  filter_upwards [hψ (r/t) (div_pos hr ht)] with n hn
  rw [div_mul_eq_mul_div] at hn
  exact (le_div_iff₀' ht).mp hn

theorem Threshold.of_bounds (hr : 0 < r) (h : Data φ r f g)
    (hu : ∀ t ≥ R, ¬ Data φ t f g) : Threshold φ r R f g := by
  have hx : r ∈ radii φ f g := ⟨hr.le, h⟩
  have hR : R ∈ upperBounds (radii φ f g) :=
    fun t ht => le_of_not_gt fun hgt => hu t hgt.le ht.2
  exact ⟨h, hu, le_csSup ⟨R,hR⟩ hx, csSup_le ⟨r,hx⟩ hR⟩

theorem Threshold.of_failure (hr : 0 < r) (h : Data φ r f g)
    (hR : ¬ Data φ R f g) (hφ : ∀ᶠ n : ℕ in atTop, 0 ≤ φ (freq n)) :
    Threshold φ r R f g :=
  .of_bounds hr h fun _ ht h' => hR (h'.of_le_radius ht hφ)

theorem Threshold.lt (h : Threshold φ r R f g) : r < R :=
  lt_of_not_ge fun hle => h.2.1 r hle h.1

theorem Threshold.isLUB (h : Threshold φ r R f g) (hr : 0 < r) :
    IsLUB (radii φ f g) (radius φ f g) :=
  isLUB_csSup ⟨r,hr.le,h.1⟩ ⟨R,fun t ht => le_of_not_gt fun hgt => h.2.1 t hgt.le ht.2⟩

theorem Threshold.radius_pos (h : Threshold φ r R f g) (hr : 0 < r) :
    0 < radius φ f g := hr.trans_le h.2.2.1

theorem Threshold.below (h : Threshold φ r R f g) (hr : 0 < r)
    (hφ : ∀ᶠ n : ℕ in atTop, 0 ≤ φ (freq n)) (ht : t < radius φ f g) :
    Data φ t f g := by
  obtain ⟨u,hu,htu⟩ := (h.isLUB hr).exists_between ht
  exact hu.2.of_le_radius htu.1.le hφ

theorem Threshold.above (h : Threshold φ r R f g) (hr : 0 < r)
    (ht : radius φ f g < t) : ¬ Data φ t f g :=
  fun hd => ht.not_ge ((h.isLUB hr).1 ⟨((h.radius_pos hr).trans ht).le, hd⟩)

open scoped Classical in
/-- No endpoint convention is imposed on the series. -/
theorem Threshold.endpoint (h : Threshold φ r R f g) (hr : 0 < r)
    (hφ : ∀ᶠ n : ℕ in atTop, 0 ≤ φ (freq n)) :
    radii φ f g =
      if Data φ (radius φ f g) f g then Icc 0 (radius φ f g) else Ico 0 (radius φ f g) := by
  ext t
  split
  · rename_i hd
    exact ⟨fun ht => ⟨ht.1, (h.isLUB hr).1 ht⟩, fun ht => ⟨ht.1, hd.of_le_radius ht.2 hφ⟩⟩
  · rename_i hd
    constructor
    · intro ht
      refine ⟨ht.1, ((h.isLUB hr).1 ht).lt_of_ne ?_⟩
      exact fun he => hd (he ▸ ht.2)
    · exact fun ht => ⟨ht.1, h.below hr hφ ht.2⟩

theorem Threshold.weaker (h : Threshold φ r R f g) (hr : 0 < r)
    (hψ : StrictlyWeaker ψ φ) (ht : 0 < t) : Data ψ t f g :=
  h.1.of_weaker hr hψ ht

theorem Threshold.stronger (h : Threshold φ r R f g) (hr : 0 < r)
    (hψ : StrictlyWeaker φ ψ) (ht : 0 < t) : ¬ Data ψ t f g :=
  fun hd => h.2.1 R le_rfl (hd.of_weaker ht hψ (hr.trans h.lt))

private theorem freq_tendsto_top : Tendsto freq atTop atTop :=
  tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ))
    (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop

theorem weaker_of_lex (h : δ < γ ∨ δ = γ ∧ d < b) :
    StrictlyWeaker (weight δ d) (weight γ b) := by
  intro ε hε
  simpa only [one_mul] using freq_tendsto_top.eventually (weight_lex h 1 hε)

theorem Threshold.orders (h : Threshold (weight γ b) r R f g) (hr : 0 < r) :
    OrderThreshold γ b f g :=
  ⟨fun _ _ hlt _ ht => h.weaker hr (weaker_of_lex hlt) ht,
   fun _ _ hgt _ ht => h.stronger hr (weaker_of_lex hgt) ht⟩

theorem data_gevrey_iff :
    Data (weight (1 / s) 0) r f g ↔ GevreyData s r f g := by
  simp only [Data, GevreyData, weight, Real.rpow_zero, mul_one]

theorem OrderThreshold.gevrey (h : OrderThreshold (1 / s) 0 f g) (hs : 0 < s) :
    GevreyThreshold s f g := by
  constructor
  · intro s' hs' t ht
    exact data_gevrey_iff.mp (h.1 _ 0 (Or.inl (one_div_lt_one_div_of_lt hs hs')) _ ht)
  · intro s' hs' hlt t ht hd
    exact h.2 _ 0 (Or.inl (one_div_lt_one_div_of_lt hs' hlt)) _ ht (data_gevrey_iff.mpr hd)

theorem Threshold.gevrey (h : Threshold (weight (1 / s) 0) r R f g)
    (hr : 0 < r) (hs : 0 < s) : GevreyThreshold s f g :=
  (h.orders hr).gevrey hs

/-- Changing finitely many physical frequencies affects no radius, even
when the series is evaluated at the critical radius. -/
theorem data_iff_of_eventuallyEq
    (he : ∀ᶠ n : ℕ in atTop, φ (freq n) = ψ (freq n)) :
    Data φ r f g ↔ Data ψ r f g :=
  ⟨fun h => h.of_eventually_le (he.mono fun _ hn => by rw [hn]),
   fun h => h.of_eventually_le (he.mono fun _ hn => by rw [hn])⟩

theorem radii_eq_of_eventuallyEq
    (he : ∀ᶠ n : ℕ in atTop, φ (freq n) = ψ (freq n)) (f g : ℝ → ℝ) :
    radii φ f g = radii ψ f g := by
  ext t
  exact and_congr_right fun _ => data_iff_of_eventuallyEq he

theorem radius_eq_of_eventuallyEq
    (he : ∀ᶠ n : ℕ in atTop, φ (freq n) = ψ (freq n)) (f g : ℝ → ℝ) :
    radius φ f g = radius ψ f g :=
  congrArg sSup (radii_eq_of_eventuallyEq he f g)

theorem threshold_iff_of_eventuallyEq
    (he : ∀ᶠ n : ℕ in atTop, φ (freq n) = ψ (freq n)) :
    Threshold φ r R f g ↔ Threshold ψ r R f g := by
  simp only [Threshold, data_iff_of_eventuallyEq he, radius_eq_of_eventuallyEq he]

/-- An optional monotone representative works for every real logarithmic
exponent with no loss at any radius. -/
theorem weight_regularization (hγ : 0 < γ) (b : ℝ) :
    ∃ ψ : ℝ → ℝ, (∀ x, 0 < ψ x) ∧ Monotone ψ ∧
      (∀ᶠ x : ℝ in atTop, ψ x = weight γ b x) ∧
      ∀ f g : ℝ → ℝ, (∀ r : ℝ, Data ψ r f g ↔ Data (weight γ b) r f g) ∧
        radii ψ f g = radii (weight γ b) f g ∧ radius ψ f g = radius (weight γ b) f g := by
  obtain ⟨x₀,hx₀,hm⟩ := weight_mono hγ b
  let ψ := fun x => weight γ b (max x₀ x)
  have he : ∀ᶠ x : ℝ in atTop, ψ x = weight γ b x :=
    (eventually_ge_atTop x₀).mono fun x hx => by simp only [ψ, max_eq_right hx]
  have he' := freq_tendsto_top.eventually he
  exact ⟨ψ, fun x => weight_pos (hx₀.trans_le (le_max_left x₀ x)) γ b,
    fun _ _ hle => hm (le_max_left ..) (le_max_left ..) (max_le_max_left _ hle),
    he, fun f g => ⟨fun _ => data_iff_of_eventuallyEq he', radii_eq_of_eventuallyEq he' f g,
      radius_eq_of_eventuallyEq he' f g⟩⟩

variable {T t' : ℝ} {u₀ u₁ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}

/-- Comparison constants can depend on the smooth time. -/
theorem data_iff_initial (hu : SmoothSolution u T u₀ u₁) (ht : t ∈ Ico 0 T)
    (φ : ℝ → ℝ) (r : ℝ) : Data φ r (u t) (velocity u t) ↔ Data φ r u₀ u₁ :=
  Gevrey.Scale.weighted_iff hu ht (W := fun n => exp (2*r*φ (freq n)))
    (fun _ => (exp_pos _).le)

theorem radii_eq_initial (hu : SmoothSolution u T u₀ u₁) (ht : t ∈ Ico 0 T)
    (φ : ℝ → ℝ) : radii φ (u t) (velocity u t) = radii φ u₀ u₁ := by
  ext r
  exact and_congr_right fun _ => data_iff_initial hu ht φ r

theorem radius_eq_initial (hu : SmoothSolution u T u₀ u₁) (ht : t ∈ Ico 0 T)
    (φ : ℝ → ℝ) : radius φ (u t) (velocity u t) = radius φ u₀ u₁ :=
  congrArg sSup (radii_eq_initial hu ht φ)

theorem radii_eq (hu : SmoothSolution u T u₀ u₁) (ht : t ∈ Ico 0 T)
    (ht' : t' ∈ Ico 0 T) (φ : ℝ → ℝ) :
    radii φ (u t) (velocity u t) = radii φ (u t') (velocity u t') :=
  (radii_eq_initial hu ht φ).trans (radii_eq_initial hu ht' φ).symm

theorem threshold_iff_initial (hu : SmoothSolution u T u₀ u₁) (ht : t ∈ Ico 0 T) :
    Threshold φ r R (u t) (velocity u t) ↔ Threshold φ r R u₀ u₁ := by
  simp only [Threshold, data_iff_initial hu ht, radius_eq_initial hu ht]

#print axioms Threshold.of_bounds
#print axioms Threshold.endpoint
#print axioms Threshold.weaker
#print axioms Threshold.stronger
#print axioms Threshold.orders
#print axioms Threshold.gevrey
#print axioms threshold_iff_of_eventuallyEq
#print axioms weight_regularization
#print axioms data_iff_initial
#print axioms radii_eq
#print axioms radius_eq_initial
#print axioms threshold_iff_initial

end Kirchhoff.Sharp
