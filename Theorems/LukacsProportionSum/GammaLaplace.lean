import Mathlib

/-!
# Laplace transform of the gamma law (Euler)
-/

open MeasureTheory ProbabilityTheory Set

namespace TuriMath.LukacsProportionSum

lemma gamma_laplace {α r : ℝ} (hα : 0 < α) (hr : 0 < r) {s : ℝ} (hs : 0 ≤ s) :
    ∫ x, Real.exp (-(s * x)) ∂(gammaMeasure α r) = (r / (r + s)) ^ α := by
  rw [gammaMeasure, integral_withDensity_eq_integral_toReal_smul
    (f := gammaPDF α r) (measurable_gammaPDFReal α r).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hr' : 0 < r + s := by linarith
  have h1 : ∀ x, (gammaPDF α r x).toReal • Real.exp (-(s * x)) =
      if 0 ≤ x then r ^ α / Real.Gamma α * (x ^ (α - 1) * Real.exp (-((r + s) * x))) else 0 := by
    intro x
    rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg hα hr x), gammaPDFReal, smul_eq_mul]
    split_ifs
    · have : Real.exp (-((r + s) * x)) = Real.exp (-(r * x)) * Real.exp (-(s * x)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [this]; ring
    · simp
  simp_rw [h1]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ici 0)]
  · have h2 : ∫ x in Ici (0:ℝ), (if 0 ≤ x then r ^ α / Real.Gamma α *
        (x ^ (α - 1) * Real.exp (-((r + s) * x))) else 0) =
        ∫ x in Ici (0:ℝ), r ^ α / Real.Gamma α * (x ^ (α - 1) * Real.exp (-((r + s) * x))) :=
      setIntegral_congr_fun measurableSet_Ici (fun x hx => by simp only [mem_Ici] at hx; simp [hx])
    rw [h2, integral_Ici_eq_integral_Ioi,
      integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hα hr']
    have hG := (Real.Gamma_pos_of_pos hα).ne'
    rw [Real.div_rpow hr.le hr'.le, one_div, Real.inv_rpow hr'.le]
    field_simp
  · intro x hx
    simp only [mem_Ici, not_le] at hx
    simp [not_le.mpr hx]

end TuriMath.LukacsProportionSum
