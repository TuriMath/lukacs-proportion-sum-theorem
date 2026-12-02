import Mathlib

/-!
# Uniqueness of a law on `(0,∞)` from its Laplace transform at the integers (Euler)
-/

open MeasureTheory

namespace TuriMath.LukacsProportionSum

lemma integrable_exp_neg_pow {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, 0 < x)
    (n : ℕ) : Integrable (fun x => Real.exp (-x) ^ n) μ := by
  refine Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop) ?_
  filter_upwards [hμ] with x hx
  have h1 : Real.exp (-x) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  have h0 : 0 ≤ Real.exp (-x) := (Real.exp_pos _).le
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 n)]
  exact pow_le_one₀ h0 h1

lemma poly_integral_eq {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, 0 < x) (hν : ∀ᵐ x ∂ν, 0 < x)
    (h : ∀ n : ℕ, ∫ x, Real.exp (-(n * x)) ∂μ = ∫ x, Real.exp (-(n * x)) ∂ν)
    (p : Polynomial ℝ) :
    ∫ x, p.eval (Real.exp (-x)) ∂μ = ∫ x, p.eval (Real.exp (-x)) ∂ν := by
  have key : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ], (∀ᵐ x ∂ρ, 0 < x) →
      ∫ x, p.eval (Real.exp (-x)) ∂ρ =
        ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * ∫ x, Real.exp (-(i * x)) ∂ρ := by
    intro ρ _ hρ
    simp_rw [Polynomial.eval_eq_sum_range]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← integral_const_mul]
      congr 1
      ext x
      rw [← Real.exp_nat_mul]; ring_nf
    · intro i _
      exact (integrable_exp_neg_pow hρ i).const_mul _
  rw [key μ hμ, key ν hν]
  exact Finset.sum_congr rfl fun i _ => by rw [h i]

lemma integrable_poly {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, 0 < x)
    (p : Polynomial ℝ) : Integrable (fun x => p.eval (Real.exp (-x))) μ := by
  simp_rw [Polynomial.eval_eq_sum_range]
  exact integrable_finsetSum _ fun i _ => (integrable_exp_neg_pow hμ i).const_mul _

theorem ext_of_laplace {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, 0 < x) (hν : ∀ᵐ x ∂ν, 0 < x)
    (h : ∀ n : ℕ, ∫ x, Real.exp (-(n * x)) ∂μ = ∫ x, Real.exp (-(n * x)) ∂ν) : μ = ν := by
  set φ : ℝ → ℝ := fun x => Real.exp (-x) with hφ
  have hφm : Measurable φ := by fun_prop
  have hφe : MeasurableEmbedding φ := by
    refine hφm.measurableEmbedding ?_
    intro a b hab
    have : -a = -b := Real.exp_injective hab
    linarith
  have hmain : μ.map φ = ν.map φ := by
    haveI : IsProbabilityMeasure (μ.map φ) :=
      (Measure.isProbabilityMeasure_map_iff hφm.aemeasurable).2 inferInstance
    haveI : IsProbabilityMeasure (ν.map φ) :=
      (Measure.isProbabilityMeasure_map_iff hφm.aemeasurable).2 inferInstance
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [integral_map hφm.aemeasurable f.continuous.aestronglyMeasurable,
      integral_map hφm.aemeasurable f.continuous.aestronglyMeasurable]
    let F : C(Set.Icc (0:ℝ) 1, ℝ) := ⟨fun t => f t, f.continuous.comp continuous_subtype_val⟩
    have hclos := polynomialFunctions_closure_eq_top 0 1
    have hF : F ∈ (polynomialFunctions (Set.Icc (0:ℝ) 1)).topologicalClosure := by
      rw [hclos]; trivial
    have hφc : Continuous φ := by fun_prop
    have hfint : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ], Integrable (fun x => f (φ x)) ρ := by
      intro ρ _
      refine Integrable.mono' (integrable_const ‖f‖)
        (f.continuous.comp hφc).aestronglyMeasurable ?_
      exact Filter.Eventually.of_forall fun x => f.norm_coe_le_norm _
    have hint : ∀ ε > 0, |∫ x, f (φ x) ∂μ - ∫ x, f (φ x) ∂ν| ≤ 2 * ε := by
      intro ε hε
      obtain ⟨g, hg, hdist⟩ := Metric.mem_closure_iff.1 hF ε hε
      have hg' : g ∈ (polynomialFunctions (Set.Icc (0:ℝ) 1) : Set _) := hg
      rw [polynomialFunctions_coe] at hg'
      obtain ⟨p, rfl⟩ := hg'
      have claim : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ], (∀ᵐ x ∂ρ, 0 < x) →
          |∫ x, f (φ x) ∂ρ - ∫ x, p.eval (φ x) ∂ρ| ≤ ε := by
        intro ρ _ hρ
        rw [← integral_sub (hfint ρ) (integrable_poly hρ p)]
        have := norm_integral_le_of_norm_le_const (μ := ρ)
          (f := fun x => f (φ x) - p.eval (φ x)) (C := ε) ?_
        · simpa using this
        · filter_upwards [hρ] with x hx
          have h0 : 0 ≤ φ x := (Real.exp_pos _).le
          have h1 : φ x ≤ 1 := by
            show Real.exp (-x) ≤ 1
            rw [Real.exp_le_one_iff]; linarith
          have := (ContinuousMap.dist_apply_le_dist (f := F)
            (g := Polynomial.toContinuousMapOnAlgHom (Set.Icc (0:ℝ) 1) p) ⟨φ x, h0, h1⟩).trans hdist.le
          rw [Real.dist_eq] at this
          simpa [F] using this
      have e := poly_integral_eq hμ hν h p
      have h1 := claim μ hμ
      have h2 := claim ν hν
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    by_contra hne
    have hpos : 0 < |∫ x, f (φ x) ∂μ - ∫ x, f (φ x) ∂ν| := abs_pos.2 (sub_ne_zero.2 hne)
    have := hint (|∫ x, f (φ x) ∂μ - ∫ x, f (φ x) ∂ν| / 4) (by positivity)
    linarith
  ext S hS
  have e : ∀ ρ : Measure ℝ, ρ S = ρ.map φ (φ '' S) := fun ρ => by
    rw [hφe.map_apply, hφe.injective.preimage_image]
  rw [e μ, e ν, hmain]

end TuriMath.LukacsProportionSum
