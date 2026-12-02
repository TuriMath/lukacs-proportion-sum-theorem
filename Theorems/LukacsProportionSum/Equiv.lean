import Theorems.LukacsProportionSum.A
import Theorems.LukacsProportionSum.B

/-!
# Lukacs's proportion-sum independence theorem — A ↔ B (Euler)

The two statements are matched piece by piece: independence (`IndepFun` vs the product rule),
the gamma law (`μ.map Y = gammaMeasure α (1/θ)` vs the explicit density with scale `θ`) and
non-degeneracy. Neither statement is proved here.
-/

open MeasureTheory ProbabilityTheory

namespace TuriMath.LukacsProportionSum

lemma indep_iff {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω → ℝ) :
    IndepFun X Y μ ↔ B.IndepRV μ X Y := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  rfl

lemma nondeg_iff {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → ℝ) :
    A.NonDegenerate μ Y ↔ B.NonDegenerate μ Y := Iff.rfl

lemma pdf_eq_ae (α θ : ℝ) (hθ : 0 < θ) :
    ∀ᵐ x : ℝ ∂volume, gammaPDF α (1 / θ) x = ENNReal.ofReal (B.gammaDensity α θ x) := by
  have h0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
    simp [ae_iff, measure_singleton]
  filter_upwards [h0] with x hx
  rw [gammaPDF_eq]
  congr 1
  rcases lt_or_gt_of_ne hx with h | h
  · simp [B.gammaDensity, not_lt.mpr h.le, not_le.mpr h]
  · simp only [B.gammaDensity, h, h.le, ite_true]
    rw [one_div, Real.inv_rpow hθ.le]
    field_simp

lemma law_iff {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → ℝ) (hY : Measurable Y)
    (α θ : ℝ) (hθ : 0 < θ) :
    μ.map Y = gammaMeasure α (1 / θ) ↔ B.HasGammaLaw μ Y α θ := by
  have key : ∀ s, MeasurableSet s →
      gammaMeasure α (1 / θ) s = ∫⁻ x in s, ENNReal.ofReal (B.gammaDensity α θ x) := by
    intro s hs
    rw [gammaMeasure, withDensity_apply _ hs]
    exact lintegral_congr_ae (ae_restrict_of_ae (pdf_eq_ae α θ hθ))
  constructor
  · intro h s hs
    rw [← key s hs, ← h, Measure.map_apply hY hs]
  · intro h
    ext s hs
    rw [Measure.map_apply hY hs, key s hs]
    exact h s hs

theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · intro h Ω _ μ _ Y₁ Y₂ m₁ m₂ p₁ p₂ n₁ n₂ hi
    have := h Ω μ Y₁ Y₂ m₁ m₂ p₁ p₂ n₁ n₂ ((indep_iff μ Y₁ Y₂).2 hi)
    rw [← indep_iff, this]
    constructor
    · rintro ⟨a₁, a₂, θ, h1, h2, h3, e₁, e₂⟩
      exact ⟨a₁, a₂, θ, h1, h2, h3, (law_iff μ Y₁ m₁ a₁ θ h3).1 e₁,
        (law_iff μ Y₂ m₂ a₂ θ h3).1 e₂⟩
    · rintro ⟨a₁, a₂, θ, h1, h2, h3, e₁, e₂⟩
      exact ⟨a₁, a₂, θ, h1, h2, h3, (law_iff μ Y₁ m₁ a₁ θ h3).2 e₁,
        (law_iff μ Y₂ m₂ a₂ θ h3).2 e₂⟩
  · intro h Ω _ μ _ Y₁ Y₂ m₁ m₂ p₁ p₂ n₁ n₂ hi
    have := h Ω μ Y₁ Y₂ m₁ m₂ p₁ p₂ n₁ n₂ ((indep_iff μ Y₁ Y₂).1 hi)
    rw [indep_iff, this]
    constructor
    · rintro ⟨a₁, a₂, θ, h1, h2, h3, e₁, e₂⟩
      exact ⟨a₁, a₂, θ, h1, h2, h3, (law_iff μ Y₁ m₁ a₁ θ h3).2 e₁,
        (law_iff μ Y₂ m₂ a₂ θ h3).2 e₂⟩
    · rintro ⟨a₁, a₂, θ, h1, h2, h3, e₁, e₂⟩
      exact ⟨a₁, a₂, θ, h1, h2, h3, (law_iff μ Y₁ m₁ a₁ θ h3).1 e₁,
        (law_iff μ Y₂ m₂ a₂ θ h3).1 e₂⟩

end TuriMath.LukacsProportionSum
