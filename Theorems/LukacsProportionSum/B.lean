import Mathlib

/-!
# Lukacs's proportion-sum independence theorem — statement B (Gauss, blind)

Source (issue TuriMath/lukacs-proportion-sum-theorem#1, Wikipedia, after Lukacs 1955):
> If Y₁ and Y₂ are non-degenerate, independent random variables, then the random variables
> W = Y₁ + Y₂ and P = Y₁ / (Y₁ + Y₂) are independently distributed if and only if both Y₁ and
> Y₂ have gamma distributions with the same scale parameter.
Scope (Hilbert, on the issue): two variables only, Y₁ and Y₂ positive almost surely.

This version is deliberately elementary: independence is written out as the product rule on
preimages of measurable sets, and "has a gamma law" is written out as
`P(Y ∈ s) = ∫_s x^(α-1) e^(-x/θ) / (Γ(α) θ^α) dx` with the *scale* θ, exactly as in the issue.

Mapping, source → Lean:
* "random variables Y₁, Y₂"            → `Y₁ Y₂ : Ω → ℝ`, `Measurable Y₁`, `Measurable Y₂`, on a
                                          probability space `(Ω, μ)` (`IsProbabilityMeasure μ`)
* "positive" (scope note)              → `∀ᵐ ω ∂μ, 0 < Y₁ ω` and the same for `Y₂`
* "non-degenerate"                     → `NonDegenerate μ Yᵢ`: no constant `c` with `Yᵢ = c` a.s.
* "independent"                        → `IndepRV μ Y₁ Y₂`: `μ(Y₁ ∈ s, Y₂ ∈ t) = μ(Y₁ ∈ s) μ(Y₂ ∈ t)`
* "W = Y₁ + Y₂"                        → `fun ω => Y₁ ω + Y₂ ω`
* "P = Y₁ / (Y₁ + Y₂)"                 → `fun ω => Y₁ ω / (Y₁ ω + Y₂ ω)`
* "W and P independently distributed"  → `IndepRV μ W P`
* "if and only if"                     → `↔`
* "both have gamma distributions"      → `HasGammaLaw μ Y₁ α₁ θ ∧ HasGammaLaw μ Y₂ α₂ θ` with
                                          shapes `0 < α₁`, `0 < α₂` (may differ)
* "with the same scale parameter"      → one scale `θ`, `0 < θ`, shared by both
-/

open MeasureTheory

namespace TuriMath.LukacsProportionSum.B

/-- Gamma density with shape `α` and scale `θ`: `x^(α-1) e^(-x/θ) / (Γ(α) θ^α)` for `x > 0`,
and `0` otherwise. -/
noncomputable def gammaDensity (α θ x : ℝ) : ℝ :=
  if 0 < x then x ^ (α - 1) * Real.exp (-x / θ) / (Real.Gamma α * θ ^ α) else 0

/-- `Y` has the gamma law with shape `α` and scale `θ`: for every measurable `s`,
`P(Y ∈ s) = ∫_s gammaDensity α θ`. -/
def HasGammaLaw {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → ℝ) (α θ : ℝ) : Prop :=
  ∀ s : Set ℝ, MeasurableSet s →
    μ (Y ⁻¹' s) = ∫⁻ x in s, ENNReal.ofReal (gammaDensity α θ x)

/-- Two real random variables are independent: the product rule on all pairs of events
`{X ∈ s}`, `{Y ∈ t}` with `s`, `t` measurable. -/
def IndepRV {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω → ℝ) : Prop :=
  ∀ s t : Set ℝ, MeasurableSet s → MeasurableSet t →
    μ (X ⁻¹' s ∩ Y ⁻¹' t) = μ (X ⁻¹' s) * μ (Y ⁻¹' t)

/-- Non-degenerate: not almost surely equal to a constant. -/
def NonDegenerate {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → ℝ) : Prop :=
  ¬ ∃ c : ℝ, ∀ᵐ ω ∂μ, Y ω = c

/-- **Lukacs's proportion-sum independence theorem** (two positive variables). -/
def Statement : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (Y₁ Y₂ : Ω → ℝ),
    Measurable Y₁ → Measurable Y₂ →
    (∀ᵐ ω ∂μ, 0 < Y₁ ω) → (∀ᵐ ω ∂μ, 0 < Y₂ ω) →
    NonDegenerate μ Y₁ → NonDegenerate μ Y₂ →
    IndepRV μ Y₁ Y₂ →
    (IndepRV μ (fun ω => Y₁ ω + Y₂ ω) (fun ω => Y₁ ω / (Y₁ ω + Y₂ ω)) ↔
      ∃ α₁ α₂ θ : ℝ, 0 < α₁ ∧ 0 < α₂ ∧ 0 < θ ∧
        HasGammaLaw μ Y₁ α₁ θ ∧ HasGammaLaw μ Y₂ α₂ θ)

/-! ## Sanity section -/

section Sanity

/-- Concrete check: shape 1 is the exponential law, density `e^(-x/θ)/θ` for `x > 0`. -/
example (θ x : ℝ) (hx : 0 < x) :
    gammaDensity 1 θ x = Real.exp (-x / θ) / θ := by
  simp [gammaDensity, hx, Real.Gamma_one]

/-- Concrete check: at `x = -1` (and any `x ≤ 0`) the density vanishes. -/
example (α θ : ℝ) : gammaDensity α θ (-1) = 0 := by
  simp [gammaDensity]

/-- The density is the right one: it agrees with Mathlib's `gammaPDF` at rate `1/θ` away from `0`,
so it integrates to `1` for every shape `α > 0` and scale `θ > 0`. -/
example (α θ : ℝ) (hα : 0 < α) (hθ : 0 < θ) :
    ∫⁻ x, ENNReal.ofReal (gammaDensity α θ x) = 1 := by
  rw [← ProbabilityTheory.lintegral_gammaPDF_eq_one hα (inv_pos.mpr hθ)]
  apply lintegral_congr_ae
  have h0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
    simp [ae_iff, measure_singleton]
  filter_upwards [h0] with x hx
  rw [ProbabilityTheory.gammaPDF_eq]
  congr 1
  rcases lt_or_gt_of_ne hx with h | h
  · simp [gammaDensity, not_lt.mpr h.le, not_le.mpr h]
  · simp only [gammaDensity, h, h.le, ite_true]
    rw [Real.inv_rpow hθ.le]
    field_simp

/-! Hypotheses can all hold at once: two fair coins on `Bool × Bool`,
`Y₁ = 1 or 2` from the first coin, `Y₂ = 1 or 2` from the second. -/

/-- One fair coin. -/
noncomputable def coin : Measure Bool := (2⁻¹ : ENNReal) • Measure.count

/-- Two independent fair coins. -/
noncomputable def twoCoins : Measure (Bool × Bool) := coin.prod coin

instance : IsProbabilityMeasure coin := by
  constructor
  rw [coin, smul_apply, Measure.count_univ]
  simp [ENNReal.inv_mul_cancel]
instance : IsProbabilityMeasure twoCoins := by unfold twoCoins; infer_instance

/-- The value `1` or `2` read off a coin. -/
def val (b : Bool) : ℝ := if b then 1 else 2

lemma coin_singleton (b : Bool) : coin {b} = 2⁻¹ := by
  simp [coin]

lemma twoCoins_point (a b : Bool) : twoCoins {(a, b)} = 4⁻¹ := by
  rw [← Set.singleton_prod_singleton, twoCoins, Measure.prod_prod, coin_singleton,
    coin_singleton, ← ENNReal.mul_inv (by simp) (by simp)]
  norm_num

lemma nonDegenerate_coin (Y : Bool × Bool → ℝ) (a₁ b₁ a₂ b₂ : Bool)
    (h : Y (a₁, b₁) ≠ Y (a₂, b₂)) : NonDegenerate twoCoins Y := by
  rintro ⟨c, hc⟩
  rw [ae_iff] at hc
  by_cases h1 : Y (a₁, b₁) = c
  · have hsub : ({(a₂, b₂)} : Set (Bool × Bool)) ⊆ {ω | ¬ Y ω = c} := by
      intro ω hω; rw [Set.mem_singleton_iff] at hω; subst hω
      simp only [Set.mem_ofPred_eq]; rw [← h1]; exact fun e => h e.symm
    have := measure_mono (μ := twoCoins) hsub
    rw [hc, twoCoins_point] at this; simp at this
  · have hsub : ({(a₁, b₁)} : Set (Bool × Bool)) ⊆ {ω | ¬ Y ω = c} := by
      intro ω hω; rw [Set.mem_singleton_iff] at hω; subst hω; exact h1
    have := measure_mono (μ := twoCoins) hsub
    rw [hc, twoCoins_point] at this; simp at this

/-- The first and second coins are independent, in the sense of `IndepRV`. -/
lemma indep_coins (f g : Bool → ℝ) :
    IndepRV twoCoins (fun ω => f ω.1) (fun ω => g ω.2) := by
  intro s t _ _
  have e1 : (fun ω : Bool × Bool => f ω.1) ⁻¹' s = (f ⁻¹' s) ×ˢ Set.univ := by ext; simp
  have e2 : (fun ω : Bool × Bool => g ω.2) ⁻¹' t = Set.univ ×ˢ (g ⁻¹' t) := by ext; simp
  rw [e1, e2, Set.prod_inter_prod, Set.inter_univ, Set.univ_inter, twoCoins,
    Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, one_mul]

/-- All hypotheses of `Statement` hold together. -/
example :
    Measurable (fun ω : Bool × Bool => val ω.1) ∧ Measurable (fun ω : Bool × Bool => val ω.2) ∧
    (∀ᵐ ω ∂twoCoins, 0 < val ω.1) ∧ (∀ᵐ ω ∂twoCoins, 0 < val ω.2) ∧
    NonDegenerate twoCoins (fun ω => val ω.1) ∧ NonDegenerate twoCoins (fun ω => val ω.2) ∧
    IndepRV twoCoins (fun ω => val ω.1) (fun ω => val ω.2) := by
  refine ⟨measurable_of_countable _, measurable_of_countable _, ?_, ?_,
    nonDegenerate_coin _ true true false false (by norm_num [val]),
    nonDegenerate_coin _ true true false false (by norm_num [val]), indep_coins val val⟩ <;>
  exact Filter.Eventually.of_forall (fun ω => by unfold val; split_ifs <;> norm_num)

/-- Concrete check against the theorem: the coins are not gamma, and indeed `W` and `P` are
*not* independent. With `s = {2}` (`W = 2` only at (1,1)) and `t = {1/2}` (`P = 1/2` at (1,1)
and (2,2)): `1/4 ≠ 1/4 · 1/2`. -/
example : ¬ IndepRV twoCoins (fun ω => val ω.1 + val ω.2)
    (fun ω => val ω.1 / (val ω.1 + val ω.2)) := by
  intro h
  have key := h {2} {1/2} (measurableSet_singleton _) (measurableSet_singleton _)
  have eW : (fun ω : Bool × Bool => val ω.1 + val ω.2) ⁻¹' {2} = {(true, true)} := by
    ext ⟨a, b⟩; cases a <;> cases b <;> norm_num [val]
  have eP : (fun ω : Bool × Bool => val ω.1 / (val ω.1 + val ω.2)) ⁻¹' {1/2} =
      {(true, true), (false, false)} := by
    ext ⟨a, b⟩; cases a <;> cases b <;> norm_num [val]
  have eI : ({(true, true)} : Set (Bool × Bool)) ∩ {(true, true), (false, false)} =
      {(true, true)} := by ext; simp
  rw [eW, eP, eI, Set.insert_eq, measure_union (by simp) (measurableSet_singleton _),
    twoCoins_point, twoCoins_point] at key
  have : (4 : ENNReal)⁻¹ = 4⁻¹ * (4⁻¹ + 4⁻¹) := key
  rw [← two_mul, ← mul_assoc] at this
  have h := congrArg ENNReal.toReal this
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at h
  norm_num at h

end Sanity

end TuriMath.LukacsProportionSum.B
