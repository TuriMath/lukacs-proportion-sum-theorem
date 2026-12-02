import Mathlib

/-!
# Lukacs's proportion-sum independence theorem — statement A (Noether)

Source (Wikipedia, "Lukacs's proportion-sum independence theorem"; E. Lukacs,
*Ann. Math. Statist.* 26 (1955) 319–324). Scope per issue #1: the two-variable theorem,
with `Y₁`, `Y₂` positive.
-/

namespace TuriMath.LukacsProportionSum.A

open MeasureTheory ProbabilityTheory

/-- A real random variable is *non-degenerate* if it is not almost surely constant. -/
def NonDegenerate {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → ℝ) : Prop :=
  ¬ ∃ c : ℝ, Y =ᵐ[μ] fun _ => c

/-- **Lukacs's proportion-sum independence theorem** (two variables, positive).

Mapping from the source quote to the Lean:
* "random variables … on one probability space": `Ω : Type`, `μ` with
  `IsProbabilityMeasure μ`, `Y₁ Y₂ : Ω → ℝ` measurable (a random variable is a measurable map).
* "positive" (issue scope, from Lukacs 1955 and the corollary): `∀ᵐ ω ∂μ, 0 < Yᵢ ω`.
* "non-degenerate": `NonDegenerate μ Yᵢ`, i.e. `Yᵢ` is not `μ`-a.e. equal to a constant.
* "independent": `IndepFun Y₁ Y₂ μ`.
* "W = Y₁ + Y₂": `fun ω => Y₁ ω + Y₂ ω`.
* "P = Y₁ / (Y₁ + Y₂)": `fun ω => Y₁ ω / (Y₁ ω + Y₂ ω)` (the denominator is a.s. positive,
  so Lean's `x / 0 = 0` convention only touches a null set).
* "W and P are independently distributed": `IndepFun W P μ`.
* "if and only if": `↔`.
* "both Y₁ and Y₂ have gamma distributions with the same scale parameter": there are shapes
  `α₁ α₂ > 0` and one scale `θ > 0` with law `μ.map Yᵢ = gammaMeasure αᵢ (1 / θ)`.
  Mathlib's `gammaMeasure a r` has shape `a` and *rate* `r`, density
  `r^a / Γ(a) · x^(a-1) · e^(-r x)` on `x ≥ 0`; rate = 1 / scale, so a common scale is the
  same as a common rate. Shapes may differ.

`Ω : Type` (universe 0) is the usual choice for a sample space. -/
def Statement : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (Y₁ Y₂ : Ω → ℝ),
    Measurable Y₁ → Measurable Y₂ →
    (∀ᵐ ω ∂μ, 0 < Y₁ ω) → (∀ᵐ ω ∂μ, 0 < Y₂ ω) →
    NonDegenerate μ Y₁ → NonDegenerate μ Y₂ →
    IndepFun Y₁ Y₂ μ →
    (IndepFun (fun ω => Y₁ ω + Y₂ ω) (fun ω => Y₁ ω / (Y₁ ω + Y₂ ω)) μ ↔
      ∃ α₁ α₂ θ : ℝ, 0 < α₁ ∧ 0 < α₂ ∧ 0 < θ ∧
        μ.map Y₁ = gammaMeasure α₁ (1 / θ) ∧ μ.map Y₂ = gammaMeasure α₂ (1 / θ))

/-! ## Sanity section

All hypotheses of `Statement` hold at once: on `Bool × Bool` with the product of two fair
coins, `Yᵢ = if (coin i) then 1 else 2` are measurable, positive, non-degenerate and
independent. -/

section Sanity

/-- A fair coin. -/
noncomputable def coin : Measure Bool :=
  (1 / 2 : ENNReal) • (Measure.dirac true + Measure.dirac false)

instance : IsProbabilityMeasure coin := by
  constructor
  simp [coin]
  exact ENNReal.inv_two_add_inv_two

/-- The value map `true ↦ 1`, `false ↦ 2`. -/
def val (b : Bool) : ℝ := if b then 1 else 2

lemma val_pos (b : Bool) : 0 < val b := by cases b <;> norm_num [val]

lemma coin_singleton_pos (b : Bool) : 0 < coin {b} := by
  cases b <;> simp [coin]

example :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Y₁ Y₂ : Ω → ℝ),
      Measurable Y₁ ∧ Measurable Y₂ ∧
      (∀ᵐ ω ∂μ, 0 < Y₁ ω) ∧ (∀ᵐ ω ∂μ, 0 < Y₂ ω) ∧
      NonDegenerate μ Y₁ ∧ NonDegenerate μ Y₂ ∧
      IndepFun Y₁ Y₂ μ := by
  refine ⟨Bool × Bool, inferInstance, coin.prod coin, inferInstance,
    fun ω => val ω.1, fun ω => val ω.2, measurable_of_finite _, measurable_of_finite _,
    Filter.Eventually.of_forall fun ω => val_pos _,
    Filter.Eventually.of_forall fun ω => val_pos _, ?_, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    have key : ∀ ω : Bool × Bool, val ω.1 = c := by
      intro ω
      by_contra hne
      have h0 : (coin.prod coin) {x | ¬ val x.1 = c} = 0 := ae_iff.mp hc
      have : (coin.prod coin) {ω} = 0 :=
        measure_mono_null (by simpa using hne) h0
      rw [← Set.singleton_prod_singleton, Measure.prod_prod] at this
      exact mul_ne_zero (coin_singleton_pos _).ne' (coin_singleton_pos _).ne' this
    have h1 := key (true, true)
    have h2 := key (false, true)
    norm_num [val] at h1 h2
    linarith
  · rintro ⟨c, hc⟩
    have key : ∀ ω : Bool × Bool, val ω.2 = c := by
      intro ω
      by_contra hne
      have h0 : (coin.prod coin) {x | ¬ val x.2 = c} = 0 := ae_iff.mp hc
      have : (coin.prod coin) {ω} = 0 :=
        measure_mono_null (by simpa using hne) h0
      rw [← Set.singleton_prod_singleton, Measure.prod_prod] at this
      exact mul_ne_zero (coin_singleton_pos _).ne' (coin_singleton_pos _).ne' this
    have h1 := key (true, true)
    have h2 := key (true, false)
    norm_num [val] at h1 h2
    linarith
  · have h : IndepFun (fun ω : Bool × Bool => ω.1) (fun ω => ω.2) (coin.prod coin) := by
      rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
        measurable_snd.aemeasurable]
      have hu : coin {false, true} = 1 := by
        rw [show ({false, true} : Set Bool) = Set.univ by ext b; cases b <;> simp]
        exact measure_univ
      simp [Measure.map_fst_prod, Measure.map_snd_prod, hu]
    exact h.comp (measurable_of_finite val) (measurable_of_finite val)

end Sanity

end TuriMath.LukacsProportionSum.A
