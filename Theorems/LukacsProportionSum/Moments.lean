import Theorems.LukacsProportionSum.Laplace

/-!
# Moment identities from the independence of `W = Y₁ + Y₂` and `P = Y₁/(Y₁+Y₂)` (Euler)
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace TuriMath.LukacsProportionSum

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma integral_pos_of_ae_pos {f : Ω → ℝ} (hf : Integrable f μ) (h : ∀ᵐ ω ∂μ, 0 < f ω) :
    0 < ∫ ω, f ω ∂μ := by
  rw [integral_pos_iff_support_of_nonneg_ae (h.mono fun ω hω => hω.le) hf]
  have : Function.support f =ᵐ[μ] Set.univ := by
    filter_upwards [h] with ω hω
    simp [Function.mem_support, hω.ne']
  rw [measure_congr this]; simp

/-- Independent `Y₁`, `Y₂`: the expectation of a product of transforms factorises. -/
lemma lap_mul {Y₁ Y₂ : Ω → ℝ} (h : IndepFun Y₁ Y₂ μ) (hY₁ : Measurable Y₁) (hY₂ : Measurable Y₂)
    (i j : ℕ) (s : ℝ) :
    ∫ ω, (Y₁ ω ^ i * Real.exp (-(s * Y₁ ω))) * (Y₂ ω ^ j * Real.exp (-(s * Y₂ ω))) ∂μ =
      lap μ Y₁ i s * lap μ Y₂ j s := by
  have h' := h.comp (φ := fun y : ℝ => y ^ i * Real.exp (-(s * y)))
    (ψ := fun y : ℝ => y ^ j * Real.exp (-(s * y))) (by fun_prop) (by fun_prop)
  exact h'.integral_fun_mul_eq_mul_integral (by fun_prop) (by fun_prop)


lemma exp_split (s a b : ℝ) :
    Real.exp (-(s * (a + b))) = Real.exp (-(s * a)) * Real.exp (-(s * b)) := by
  rw [← Real.exp_add]; congr 1; ring

lemma integrable_term {Y₁ Y₂ : Ω → ℝ} (hY₁ : Measurable Y₁) (hY₂ : Measurable Y₂)
    (hp₁ : ∀ᵐ ω ∂μ, 0 < Y₁ ω) (hp₂ : ∀ᵐ ω ∂μ, 0 < Y₂ ω) (i j : ℕ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun ω => (Y₁ ω ^ i * Real.exp (-(s * Y₁ ω))) *
      (Y₂ ω ^ j * Real.exp (-(s * Y₂ ω)))) μ := by
  refine Integrable.mono' (integrable_const (((i.factorial : ℝ) / s ^ i) *
    ((j.factorial : ℝ) / s ^ j))) (by fun_prop) ?_
  filter_upwards [hp₁, hp₂] with ω h1 h2
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul (pow_exp_le hs h1.le i) (pow_exp_le hs h2.le j) (by positivity) (by positivity)

lemma int_W1 {Y₁ Y₂ : Ω → ℝ} (h : IndepFun Y₁ Y₂ μ) (hY₁ : Measurable Y₁) (hY₂ : Measurable Y₂)
    (hp₁ : ∀ᵐ ω ∂μ, 0 < Y₁ ω) (hp₂ : ∀ᵐ ω ∂μ, 0 < Y₂ ω) {s : ℝ} (hs : 0 < s) :
    ∫ ω, (Y₁ ω + Y₂ ω) ^ 1 * Real.exp (-(s * (Y₁ ω + Y₂ ω))) ∂μ =
      lap μ Y₁ 1 s * lap μ Y₂ 0 s + lap μ Y₁ 0 s * lap μ Y₂ 1 s := by
  have e : ∀ ω, (Y₁ ω + Y₂ ω) ^ 1 * Real.exp (-(s * (Y₁ ω + Y₂ ω))) =
      (Y₁ ω ^ 1 * Real.exp (-(s * Y₁ ω))) * (Y₂ ω ^ 0 * Real.exp (-(s * Y₂ ω))) +
      (Y₁ ω ^ 0 * Real.exp (-(s * Y₁ ω))) * (Y₂ ω ^ 1 * Real.exp (-(s * Y₂ ω))) := by
    intro ω
    rw [exp_split]
    simp only [pow_one, pow_zero, one_mul]
    ring
  simp_rw [e]
  rw [integral_add (integrable_term hY₁ hY₂ hp₁ hp₂ 1 0 hs) (integrable_term hY₁ hY₂ hp₁ hp₂ 0 1 hs),
    lap_mul h hY₁ hY₂, lap_mul h hY₁ hY₂]


lemma int_W2 {Y₁ Y₂ : Ω → ℝ} (h : IndepFun Y₁ Y₂ μ) (hY₁ : Measurable Y₁) (hY₂ : Measurable Y₂)
    (hp₁ : ∀ᵐ ω ∂μ, 0 < Y₁ ω) (hp₂ : ∀ᵐ ω ∂μ, 0 < Y₂ ω) {s : ℝ} (hs : 0 < s) :
    ∫ ω, (Y₁ ω + Y₂ ω) ^ 2 * Real.exp (-(s * (Y₁ ω + Y₂ ω))) ∂μ =
      lap μ Y₁ 2 s * lap μ Y₂ 0 s + 2 * (lap μ Y₁ 1 s * lap μ Y₂ 1 s) +
        lap μ Y₁ 0 s * lap μ Y₂ 2 s := by
  have e : ∀ ω, (Y₁ ω + Y₂ ω) ^ 2 * Real.exp (-(s * (Y₁ ω + Y₂ ω))) =
      (Y₁ ω ^ 2 * Real.exp (-(s * Y₁ ω))) * (Y₂ ω ^ 0 * Real.exp (-(s * Y₂ ω))) +
      2 * ((Y₁ ω ^ 1 * Real.exp (-(s * Y₁ ω))) * (Y₂ ω ^ 1 * Real.exp (-(s * Y₂ ω)))) +
      (Y₁ ω ^ 0 * Real.exp (-(s * Y₁ ω))) * (Y₂ ω ^ 2 * Real.exp (-(s * Y₂ ω))) := by
    intro ω
    rw [exp_split]
    simp only [pow_one, pow_zero, one_mul]
    ring
  simp_rw [e]
  have i1 := integrable_term hY₁ hY₂ hp₁ hp₂ 2 0 hs
  have i2 := (integrable_term hY₁ hY₂ hp₁ hp₂ 1 1 hs).const_mul 2
  have i3 := integrable_term hY₁ hY₂ hp₁ hp₂ 0 2 hs
  have i12 : Integrable (fun ω => (Y₁ ω ^ 2 * Real.exp (-(s * Y₁ ω))) *
      (Y₂ ω ^ 0 * Real.exp (-(s * Y₂ ω))) + 2 * ((Y₁ ω ^ 1 * Real.exp (-(s * Y₁ ω))) *
      (Y₂ ω ^ 1 * Real.exp (-(s * Y₂ ω))))) μ := i1.add i2
  rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul,
    lap_mul h hY₁ hY₂, lap_mul h hY₁ hY₂, lap_mul h hY₁ hY₂]

/-- The key identity: `E[Y₁^k e^{-sW}] = E[P^k] · E[W^k e^{-sW}]`, from `W ⟂ P`. -/
lemma key_identity {Y₁ Y₂ : Ω → ℝ} (hY₁ : Measurable Y₁) (hY₂ : Measurable Y₂)
    (hp₁ : ∀ᵐ ω ∂μ, 0 < Y₁ ω) (hp₂ : ∀ᵐ ω ∂μ, 0 < Y₂ ω)
    (hWP : IndepFun (fun ω => Y₁ ω + Y₂ ω) (fun ω => Y₁ ω / (Y₁ ω + Y₂ ω)) μ) (k : ℕ) (s : ℝ) :
    ∫ ω, Y₁ ω ^ k * Real.exp (-(s * (Y₁ ω + Y₂ ω))) ∂μ =
      (∫ ω, (Y₁ ω / (Y₁ ω + Y₂ ω)) ^ k ∂μ) *
        ∫ ω, (Y₁ ω + Y₂ ω) ^ k * Real.exp (-(s * (Y₁ ω + Y₂ ω))) ∂μ := by
  have h := hWP.comp (φ := fun w : ℝ => w ^ k * Real.exp (-(s * w)))
    (ψ := fun x : ℝ => x ^ k) (by fun_prop) (by fun_prop)
  have hPm : Measurable (fun ω => Y₁ ω / (Y₁ ω + Y₂ ω)) := hY₁.div (hY₁.add hY₂)
  have h2 := h.integral_fun_mul_eq_mul_integral
    (((by fun_prop : Measurable (fun w : ℝ => w ^ k * Real.exp (-(s * w)))).comp
      (hY₁.add hY₂)).aestronglyMeasurable)
    (((by fun_prop : Measurable (fun x : ℝ => x ^ k)).comp hPm).aestronglyMeasurable)
  simp only [Function.comp] at h2
  rw [mul_comm, ← h2]
  refine integral_congr_ae ?_
  filter_upwards [hp₁, hp₂] with ω h1 h2'
  have hne : Y₁ ω + Y₂ ω ≠ 0 := by positivity
  have e : (Y₁ ω / (Y₁ ω + Y₂ ω)) ^ k * (Y₁ ω + Y₂ ω) ^ k = Y₁ ω ^ k := by
    rw [← mul_pow, div_mul_cancel₀ _ hne]
  calc Y₁ ω ^ k * Real.exp (-(s * (Y₁ ω + Y₂ ω)))
      = ((Y₁ ω / (Y₁ ω + Y₂ ω)) ^ k * (Y₁ ω + Y₂ ω) ^ k) *
        Real.exp (-(s * (Y₁ ω + Y₂ ω))) := by rw [e]
    _ = _ := by ring

end TuriMath.LukacsProportionSum
