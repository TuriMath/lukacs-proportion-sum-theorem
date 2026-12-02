import Theorems.LukacsProportionSum.Change
import Theorems.LukacsProportionSum.Equiv

/-!
# Lukacs's theorem, direction (⇐): gamma laws with a common scale give `W ⟂ P` (Euler)
-/

open MeasureTheory ProbabilityTheory ENNReal

namespace TuriMath.LukacsProportionSum

lemma indep_of_rect {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W P : Ω → ℝ) (Φ Ψ : Set ℝ → ℝ≥0∞)
    (h : ∀ s t : Set ℝ, MeasurableSet s → MeasurableSet t →
      μ (W ⁻¹' s ∩ P ⁻¹' t) = Φ s * Ψ t) : IndepFun W P μ := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have h1 : μ (W ⁻¹' s) = Φ s * Ψ Set.univ := by
    rw [← h s Set.univ hs MeasurableSet.univ]; simp
  have h2 : μ (P ⁻¹' t) = Φ Set.univ * Ψ t := by
    rw [← h Set.univ t MeasurableSet.univ ht]; simp
  have h3 : Φ Set.univ * Ψ Set.univ = 1 := by
    rw [← h Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ]; simp
  rw [h s t hs ht, h1, h2]
  calc Φ s * Ψ t = Φ s * Ψ t * (Φ Set.univ * Ψ Set.univ) := by rw [h3, mul_one]
    _ = _ := by ring

/-- The explicit gamma density as an `ℝ≥0∞`-valued function. -/
noncomputable def fd (α θ : ℝ) (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (B.gammaDensity α θ x)

lemma measurable_fd (α θ : ℝ) : Measurable (fd α θ) := by
  unfold fd B.gammaDensity
  refine ENNReal.measurable_ofReal.comp ?_
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

lemma fd_nonpos (α θ : ℝ) {x : ℝ} (hx : x ≤ 0) : fd α θ x = 0 := by
  simp [fd, B.gammaDensity, not_lt.2 hx]

/-- The product density factors. -/
noncomputable def Aw (a b θ : ℝ) (w : ℝ) : ℝ≥0∞ :=
  if 0 < w then ENNReal.ofReal (w ^ (a + b - 1) * Real.exp (-w / θ) /
    (Real.Gamma a * θ ^ a * (Real.Gamma b * θ ^ b))) else 0

noncomputable def Bp (a b : ℝ) (p : ℝ) : ℝ≥0∞ :=
  if 0 < p ∧ p < 1 then ENNReal.ofReal (p ^ (a - 1) * (1 - p) ^ (b - 1)) else 0

lemma measurable_Aw (a b θ : ℝ) : Measurable (Aw a b θ) := by
  unfold Aw
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact ENNReal.measurable_ofReal.comp (by fun_prop)

lemma measurable_Bp (a b : ℝ) : Measurable (Bp a b) := by
  unfold Bp
  refine Measurable.ite (measurableSet_Ioo (a := (0:ℝ)) (b := 1)) ?_ measurable_const
  exact ENNReal.measurable_ofReal.comp (by fun_prop)

lemma density_split (a b θ : ℝ) (ha : 0 < a) (hb : 0 < b) (hθ : 0 < θ) (w p : ℝ) :
    ENNReal.ofReal w * (fd a θ (w * p) * fd b θ (w * (1 - p))) = Aw a b θ w * Bp a b p := by
  rcases le_or_gt w 0 with hw | hw
  · simp [ENNReal.ofReal_of_nonpos hw, Aw, not_lt.2 hw]
  rcases le_or_gt p 0 with hp | hp
  · rw [fd_nonpos a θ (by nlinarith)]
    simp [Bp, not_lt.2 hp]
  rcases le_or_gt 1 p with hp1 | hp1
  · rw [fd_nonpos b θ (by nlinarith)]
    simp [Bp, not_lt.2 hp1]
  have h1p : 0 < 1 - p := by linarith
  have hwp : 0 < w * p := by positivity
  have hwq : 0 < w * (1 - p) := by positivity
  have hD1 : 0 < Real.Gamma a * θ ^ a := mul_pos (Real.Gamma_pos_of_pos ha) (Real.rpow_pos_of_pos hθ a)
  have hD2 : 0 < Real.Gamma b * θ ^ b := mul_pos (Real.Gamma_pos_of_pos hb) (Real.rpow_pos_of_pos hθ b)
  simp only [fd, B.gammaDensity, Aw, Bp, hw, hwp, hwq, hp, hp1, and_self, ite_true]
  generalize Real.Gamma a * θ ^ a = D1 at hD1 ⊢
  generalize Real.Gamma b * θ ^ b = D2 at hD2 ⊢
  have n1 : 0 ≤ (w * p) ^ (a - 1) * Real.exp (-(w * p) / θ) / D1 := by positivity
  have n2 : 0 ≤ w ^ (a + b - 1) * Real.exp (-w / θ) / (D1 * D2) := by positivity
  rw [← ENNReal.ofReal_mul n1, ← ENNReal.ofReal_mul hw.le, ← ENNReal.ofReal_mul n2]
  congr 1
  rw [Real.mul_rpow hw.le hp.le, Real.mul_rpow hw.le h1p.le]
  have e1 : w ^ (a + b - 1) = w * (w ^ (a - 1) * w ^ (b - 1)) := by
    rw [← Real.rpow_add hw, show a + b - 1 = 1 + (a - 1 + (b - 1)) by ring, Real.rpow_add hw,
      Real.rpow_one]
  have e2 : Real.exp (-w / θ) = Real.exp (-(w * p) / θ) * Real.exp (-(w * (1 - p)) / θ) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e1, e2]
  field_simp


theorem backward {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y₁ Y₂ : Ω → ℝ) (hY₁ : Measurable Y₁) (hY₂ : Measurable Y₂) (hI : IndepFun Y₁ Y₂ μ)
    (a b θ : ℝ) (ha : 0 < a) (hb : 0 < b) (hθ : 0 < θ)
    (h₁ : B.HasGammaLaw μ Y₁ a θ) (h₂ : B.HasGammaLaw μ Y₂ b θ) :
    IndepFun (fun ω => Y₁ ω + Y₂ ω) (fun ω => Y₁ ω / (Y₁ ω + Y₂ ω)) μ := by
  have hm : ∀ (Y : Ω → ℝ), Measurable Y → ∀ α : ℝ, B.HasGammaLaw μ Y α θ →
      μ.map Y = volume.withDensity (fd α θ) := by
    intro Y hY α h
    ext s hs
    rw [Measure.map_apply hY hs, withDensity_apply _ hs]
    exact h s hs
  have hjoint := (indepFun_iff_map_prod_eq_prod_map_map hY₁.aemeasurable hY₂.aemeasurable).1 hI
  rw [hm Y₁ hY₁ a h₁, hm Y₂ hY₂ b h₂,
    prod_withDensity (measurable_fd a θ) (measurable_fd b θ)] at hjoint
  refine indep_of_rect μ _ _ (fun s => ∫⁻ w, s.indicator (Aw a b θ) w)
    (fun t => ∫⁻ p, t.indicator (Bp a b) p) ?_
  intro s t hs ht
  set T : ℝ × ℝ → ℝ × ℝ := fun z => (z.1 + z.2, z.1 / (z.1 + z.2)) with hT
  have hTm : Measurable T := (measurable_fst.add measurable_snd).prodMk
    (measurable_fst.div (measurable_fst.add measurable_snd))
  have hS : MeasurableSet (T ⁻¹' (s ×ˢ t)) := hTm (hs.prod ht)
  have e1 : (fun ω => Y₁ ω + Y₂ ω) ⁻¹' s ∩ (fun ω => Y₁ ω / (Y₁ ω + Y₂ ω)) ⁻¹' t =
      (fun ω => (Y₁ ω, Y₂ ω)) ⁻¹' (T ⁻¹' (s ×ˢ t)) := by
    ext ω; simp [hT]
  rw [e1, ← Measure.map_apply (hY₁.prodMk hY₂) hS, hjoint, withDensity_apply _ hS,
    ← lintegral_indicator hS]
  set H : ℝ → ℝ → ℝ≥0∞ := fun w p => s.indicator (fun _ => 1) w * t.indicator (fun _ => 1) p
    with hH
  have hHm : Measurable (Function.uncurry H) :=
    ((measurable_const.indicator hs).comp measurable_fst).mul
      ((measurable_const.indicator ht).comp measurable_snd)
  have e2 : ∀ z : ℝ × ℝ, (T ⁻¹' (s ×ˢ t)).indicator (fun z => fd a θ z.1 * fd b θ z.2) z =
      H (z.1 + z.2) (z.1 / (z.1 + z.2)) * (fd a θ z.1 * fd b θ z.2) := by
    intro z
    by_cases h1 : z.1 + z.2 ∈ s <;> by_cases h2 : z.1 / (z.1 + z.2) ∈ t <;>
      simp [Set.indicator, hH, hT, h1, h2]
  simp_rw [e2]
  have hF : Measurable (fun z : ℝ × ℝ => H (z.1 + z.2) (z.1 / (z.1 + z.2)) *
      (fd a θ z.1 * fd b θ z.2)) := by
    refine (hHm.comp hTm).mul ?_
    exact ((measurable_fd a θ).comp measurable_fst).mul ((measurable_fd b θ).comp measurable_snd)
  rw [lintegral_prod _ hF.aemeasurable]
  rw [change_of_variables (measurable_fd a θ) (measurable_fd b θ) (fun x hx => fd_nonpos a θ hx)
    (fun x hx => fd_nonpos b θ hx) hHm]
  have e3 : ∀ w p : ℝ, H w p * (ENNReal.ofReal w * (fd a θ (w * p) * fd b θ (w * (1 - p)))) =
      s.indicator (Aw a b θ) w * t.indicator (Bp a b) p := by
    intro w p
    rw [density_split a b θ ha hb hθ]
    by_cases h1 : w ∈ s <;> by_cases h2 : p ∈ t <;> simp [hH, Set.indicator, h1, h2]
  simp_rw [e3]
  have e4 : ∀ w : ℝ, ∫⁻ p, s.indicator (Aw a b θ) w * t.indicator (Bp a b) p =
      s.indicator (Aw a b θ) w * ∫⁻ p, t.indicator (Bp a b) p :=
    fun w => lintegral_const_mul _ ((measurable_Bp a b).indicator ht)
  simp_rw [e4]
  exact lintegral_mul_const _ ((measurable_Aw a b θ).indicator hs)

end TuriMath.LukacsProportionSum
