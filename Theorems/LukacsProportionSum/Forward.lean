import Theorems.LukacsProportionSum.Identify
import Theorems.LukacsProportionSum.Moments

/-!
# Lukacs's theorem, direction (⇒): independence of `W` and `P` forces gamma laws (Euler)
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace TuriMath.LukacsProportionSum

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma lhs_eq {Y₁ Y₂ : Ω → ℝ} (h : IndepFun Y₁ Y₂ μ) (hY₁ : Measurable Y₁) (hY₂ : Measurable Y₂)
    (k : ℕ) (s : ℝ) :
    ∫ ω, Y₁ ω ^ k * Real.exp (-(s * (Y₁ ω + Y₂ ω))) ∂μ = lap μ Y₁ k s * lap μ Y₂ 0 s := by
  rw [← lap_mul h hY₁ hY₂ k 0 s]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [pow_zero, one_mul]
  rw [exp_split]; ring

theorem forward (Y₁ Y₂ : Ω → ℝ) (hY₁ : Measurable Y₁) (hY₂ : Measurable Y₂)
    (hp₁ : ∀ᵐ ω ∂μ, 0 < Y₁ ω) (hp₂ : ∀ᵐ ω ∂μ, 0 < Y₂ ω)
    (nd₁ : ¬ ∃ c : ℝ, Y₁ =ᵐ[μ] fun _ => c)
    (hI : IndepFun Y₁ Y₂ μ)
    (hWP : IndepFun (fun ω => Y₁ ω + Y₂ ω) (fun ω => Y₁ ω / (Y₁ ω + Y₂ ω)) μ) :
    ∃ α₁ α₂ θ : ℝ, 0 < α₁ ∧ 0 < α₂ ∧ 0 < θ ∧
      μ.map Y₁ = gammaMeasure α₁ (1 / θ) ∧ μ.map Y₂ = gammaMeasure α₂ (1 / θ) := by
  -- the proportion `P` lies in `(0,1)` a.s.
  set P : Ω → ℝ := fun ω => Y₁ ω / (Y₁ ω + Y₂ ω) with hP
  have hPm : Measurable P := hY₁.div (hY₁.add hY₂)
  have hP0 : ∀ᵐ ω ∂μ, 0 < P ω := by
    filter_upwards [hp₁, hp₂] with ω h1 h2
    exact div_pos h1 (by positivity)
  have hP1 : ∀ᵐ ω ∂μ, P ω < 1 := by
    filter_upwards [hp₁, hp₂] with ω h1 h2
    rw [hP]; simp only
    rw [div_lt_one (by positivity)]; linarith
  have hPint : ∀ k : ℕ, Integrable (fun ω => P ω ^ k) μ := by
    intro k
    refine Integrable.mono' (integrable_const (1 : ℝ)) (hPm.pow_const k).aestronglyMeasurable ?_
    filter_upwards [hP0, hP1] with ω h0 h1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_one₀ h0.le h1.le
  set p : ℝ := ∫ ω, P ω ∂μ with hp
  set q : ℝ := ∫ ω, P ω ^ 2 ∂μ with hq
  have hp_int : Integrable P μ := by simpa using hPint 1
  have hp0 : 0 < p := integral_pos_of_ae_pos hp_int hP0
  have hp1 : p < 1 := by
    have : 0 < ∫ ω, (1 - P ω) ∂μ :=
      integral_pos_of_ae_pos ((integrable_const 1).sub hp_int)
        (hP1.mono fun ω h => by linarith)
    rw [integral_sub (integrable_const 1) hp_int] at this
    simp at this
    linarith
  have hqp : q < p := by
    have : 0 < ∫ ω, (P ω - P ω ^ 2) ∂μ :=
      integral_pos_of_ae_pos (hp_int.sub (hPint 2))
        (by
          filter_upwards [hP0, hP1] with ω h0 h1
          nlinarith)
    rw [integral_sub hp_int (hPint 2)] at this
    linarith
  -- the two moment identities
  have hk1 : ∀ s : ℝ, 0 < s → lap μ Y₁ 1 s * lap μ Y₂ 0 s =
      p * (lap μ Y₁ 1 s * lap μ Y₂ 0 s + lap μ Y₁ 0 s * lap μ Y₂ 1 s) := by
    intro s hs
    have h := key_identity hY₁ hY₂ hp₁ hp₂ hWP 1 s
    rw [lhs_eq hI hY₁ hY₂, int_W1 hI hY₁ hY₂ hp₁ hp₂ hs] at h
    simpa [hp] using h
  have hk2 : ∀ s : ℝ, 0 < s → lap μ Y₁ 2 s * lap μ Y₂ 0 s =
      q * (lap μ Y₁ 2 s * lap μ Y₂ 0 s + 2 * (lap μ Y₁ 1 s * lap μ Y₂ 1 s) +
        lap μ Y₁ 0 s * lap μ Y₂ 2 s) := by
    intro s hs
    have h := key_identity hY₁ hY₂ hp₁ hp₂ hWP 2 s
    rw [lhs_eq hI hY₁ hY₂, int_W2 hI hY₁ hY₂ hp₁ hp₂ hs] at h
    exact h
  obtain ⟨a, b, ha, hb, hpos, hr⟩ := ode_core (lap μ Y₁ 0) (lap μ Y₂ 0) (lap μ Y₁ 1) (lap μ Y₂ 1)
    (lap μ Y₁ 2) (lap μ Y₂ 2) p q hp0 hp1 hqp
    (fun s hs => lap_pos hY₁ hp₁ 0 hs) (fun s hs => lap_pos hY₂ hp₂ 0 hs)
    (fun s hs => lap_pos hY₁ hp₁ 1 hs) (fun s hs => lap_pos hY₂ hp₂ 1 hs)
    (fun s hs => lap_hasDerivAt hY₁ hp₁ 0 hs) (fun s hs => lap_hasDerivAt hY₂ hp₂ 0 hs)
    (fun s hs => lap_hasDerivAt hY₁ hp₁ 1 hs) (fun s hs => lap_hasDerivAt hY₂ hp₂ 1 hs)
    (fun s hs => by have := hk1 s hs; linarith)
    (fun s hs => by have := hk2 s hs; linarith)
  have hc : 0 < (1 - p) / p := div_pos (by linarith) hp0
  rcases hb.lt_or_eq with hb' | hb'
  · have i1 := identify hY₁ hp₁ a b 1 ha hb' one_pos hpos (fun s hs => (hr s hs).1)
    have i2 := identify hY₂ hp₂ a b ((1 - p) / p) ha hb' hc hpos (fun s hs => (hr s hs).2)
    have ha' := i1.1
    refine ⟨1 / b, ((1 - p) / p) / b, b / a, div_pos one_pos hb', div_pos hc hb',
      div_pos hb' ha', ?_, ?_⟩
    · rw [one_div_div]; exact i1.2
    · rw [one_div_div]; exact i2.2
  · exfalso
    subst hb'
    have ha' : 0 < a := by simpa using hpos 1 one_pos
    refine nd₁ (identify_degenerate hY₁ hp₁ a ha' fun s hs => ?_)
    simpa using (hr s hs).1

end TuriMath.LukacsProportionSum
