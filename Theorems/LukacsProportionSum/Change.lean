import Mathlib

/-!
# The change of variables `(y₁, y₂) ↦ (w, p) = (y₁ + y₂, y₁/(y₁+y₂))` for lower integrals (Euler)

Done by two one-dimensional substitutions (a shift, then a scaling) and a Tonelli swap.
-/

open MeasureTheory ENNReal

namespace TuriMath.LukacsProportionSum

lemma lintegral_scale {g : ℝ → ℝ≥0∞} (hg : Measurable g) {w : ℝ} (hw : 0 < w) :
    ∫⁻ y, g y = ENNReal.ofReal w * ∫⁻ p, g (w * p) := by
  have h := lintegral_map (μ := (volume : Measure ℝ)) hg (measurable_const_mul w)
  rw [Real.map_volume_mul_left hw.ne', lintegral_smul_measure] at h
  rw [← h, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul hw.le, abs_of_pos (inv_pos.2 hw),
    mul_inv_cancel₀ hw.ne']
  simp

lemma change_of_variables {f₁ f₂ : ℝ → ℝ≥0∞} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (z₁ : ∀ x, x ≤ 0 → f₁ x = 0) (z₂ : ∀ x, x ≤ 0 → f₂ x = 0) {H : ℝ → ℝ → ℝ≥0∞}
    (hH : Measurable (Function.uncurry H)) :
    ∫⁻ y₁, ∫⁻ y₂, H (y₁ + y₂) (y₁ / (y₁ + y₂)) * (f₁ y₁ * f₂ y₂) =
      ∫⁻ w, ∫⁻ p, H w p * (ENNReal.ofReal w * (f₁ (w * p) * f₂ (w * (1 - p)))) := by
  -- shift
  have step1 : ∀ y₁ : ℝ, ∫⁻ y₂, H (y₁ + y₂) (y₁ / (y₁ + y₂)) * (f₁ y₁ * f₂ y₂) =
      ∫⁻ w, H w (y₁ / w) * (f₁ y₁ * f₂ (w - y₁)) := by
    intro y₁
    rw [← lintegral_sub_right_eq_self
      (fun y₂ => H (y₁ + y₂) (y₁ / (y₁ + y₂)) * (f₁ y₁ * f₂ y₂)) y₁]
    simp
  simp_rw [step1]
  -- swap
  have hK : Measurable (Function.uncurry fun y₁ w : ℝ => H w (y₁ / w) * (f₁ y₁ * f₂ (w - y₁))) := by
    have h1 : Measurable fun z : ℝ × ℝ => H z.2 (z.1 / z.2) :=
      hH.comp (measurable_snd.prodMk (measurable_fst.div measurable_snd))
    have h2 : Measurable fun z : ℝ × ℝ => f₁ z.1 := hf₁.comp measurable_fst
    have h3 : Measurable fun z : ℝ × ℝ => f₂ (z.2 - z.1) := hf₂.comp (measurable_snd.sub measurable_fst)
    exact h1.mul (h2.mul h3)
  rw [lintegral_lintegral_swap hK.aemeasurable]
  refine lintegral_congr fun w => ?_
  rcases le_or_gt w 0 with hw | hw
  · have : ∀ y₁ : ℝ, f₁ y₁ * f₂ (w - y₁) = 0 := by
      intro y₁
      rcases le_or_gt y₁ 0 with h | h
      · rw [z₁ y₁ h, zero_mul]
      · rw [z₂ (w - y₁) (by linarith), mul_zero]
    simp [this, ENNReal.ofReal_of_nonpos hw]
  · have hg : Measurable fun y₁ : ℝ => H w (y₁ / w) * (f₁ y₁ * f₂ (w - y₁)) := by
      have := hK.comp (measurable_id.prodMk (measurable_const (a := w)))
      exact this
    rw [lintegral_scale hg hw, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun p => ?_
    rw [mul_div_cancel_left₀ _ hw.ne', show w - w * p = w * (1 - p) by ring]
    ring

end TuriMath.LukacsProportionSum
