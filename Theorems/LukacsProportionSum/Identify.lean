import Theorems.LukacsProportionSum.Laplace
import Theorems.LukacsProportionSum.Ode
import Theorems.LukacsProportionSum.Uniq
import Theorems.LukacsProportionSum.GammaLaplace

/-!
# Identifying a law from `E[Y e^{-sY}] / E[e^{-sY}] = γ/(a+bs)` (Euler)
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace TuriMath.LukacsProportionSum

lemma ratio_const {L Φ G : ℝ → ℝ} (hL : ∀ s : ℝ, 0 < s → HasDerivAt L (-(G s * L s)) s)
    (hΦ : ∀ s : ℝ, 0 < s → HasDerivAt Φ (G s * Φ s) s) :
    ∃ C, ∀ s : ℝ, 0 < s → L s * Φ s = C := by
  refine const_of_hasDerivAt_zero (f := fun s => L s * Φ s) fun s hs => ?_
  have := (hL s hs).mul (hΦ s hs)
  convert this using 1
  ring

lemma ae_pos_gamma {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    ∀ᵐ x ∂(gammaMeasure α r), 0 < x := by
  have h1 : gammaMeasure α r (Set.Iio 0) = 0 := by
    rw [gammaMeasure, withDensity_apply _ measurableSet_Iio,
      setLIntegral_congr_fun measurableSet_Iio (fun x (hx : x < 0) => gammaPDF_of_neg hx),
      lintegral_zero]
  have h2 : ∀ᵐ x ∂(gammaMeasure α r), x ≠ 0 := by
    have : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by simp [ae_iff, measure_singleton]
    exact (withDensity_absolutelyContinuous _ _) this
  have h3 : ∀ᵐ x ∂(gammaMeasure α r), ¬ x < 0 := by
    rw [ae_iff]; simp only [not_not]; exact h1
  filter_upwards [h2, h3] with x hx hx'
  exact lt_of_le_of_ne (not_lt.1 hx') (Ne.symm hx)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma identify {Y : Ω → ℝ} (hY : Measurable Y) (hp : ∀ᵐ ω ∂μ, 0 < Y ω) (a b γ : ℝ)
    (ha : 0 ≤ a) (hb : 0 < b) (hγ : 0 < γ) (hpos : ∀ s : ℝ, 0 < s → 0 < a + b * s)
    (hratio : ∀ s : ℝ, 0 < s → lap μ Y 1 s / lap μ Y 0 s = γ / (a + b * s)) :
    0 < a ∧ μ.map Y = gammaMeasure (γ / b) (a / b) := by
  set e : ℝ := γ / b with he
  have he0 : 0 < e := div_pos hγ hb
  set Φ : ℝ → ℝ := fun s => (a + b * s) ^ e with hΦ
  set G : ℝ → ℝ := fun s => γ / (a + b * s) with hG
  have hL0 : ∀ s : ℝ, 0 < s → 0 < lap μ Y 0 s := fun s hs => lap_pos hY hp 0 hs
  have dL : ∀ s : ℝ, 0 < s → HasDerivAt (lap μ Y 0) (-(G s * lap μ Y 0 s)) s := by
    intro s hs
    have h := lap_hasDerivAt (μ := μ) hY hp 0 hs
    have hr := hratio s hs
    rw [div_eq_iff (hL0 s hs).ne'] at hr
    have : lap μ Y (0 + 1) s = G s * lap μ Y 0 s := by
      simpa [hG] using hr
    rw [this] at h
    exact h
  have dΦ : ∀ s : ℝ, 0 < s → HasDerivAt Φ (G s * Φ s) s := by
    intro s hs
    have h1 : HasDerivAt (fun s : ℝ => a + b * s) b s := by
      simpa using ((hasDerivAt_id s).const_mul b).const_add a
    have h2 := h1.rpow_const (p := e) (Or.inl (hpos s hs).ne')
    convert h2 using 1
    have hne := (hpos s hs).ne'
    rw [hG, hΦ, Real.rpow_sub_one hne, he]
    field_simp
  obtain ⟨C, hC⟩ := ratio_const dL dΦ
  -- the limit at `0+`
  have hlim1 := tendsto_lap_zero (μ := μ) hY hp
  have hlim2 : Tendsto Φ (𝓝[>] 0) (𝓝 (a ^ e)) := by
    have hc : ContinuousAt (fun s : ℝ => (a + b * s) ^ e) 0 := by
      apply ContinuousAt.rpow_const (by fun_prop)
      exact Or.inr he0.le
    have := hc.tendsto
    simp only [mul_zero, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hlim3 := hlim1.mul hlim2
  rw [one_mul] at hlim3
  have hlim4 : Tendsto (fun s => lap μ Y 0 s * Φ s) (𝓝[>] 0) (𝓝 C) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hC s hs).symm
  have hCa : C = a ^ e := tendsto_nhds_unique hlim4 hlim3
  have hapos : 0 < a := by
    rcases ha.lt_or_eq with h | h
    · exact h
    · exfalso
      have h1 := hC 1 one_pos
      have : 0 < lap μ Y 0 1 * Φ 1 :=
        mul_pos (hL0 1 one_pos) (Real.rpow_pos_of_pos (hpos 1 one_pos) e)
      rw [h1, hCa, ← h, Real.zero_rpow he0.ne'] at this
      exact lt_irrefl _ this
  refine ⟨hapos, ?_⟩
  have hr : 0 < a / b := div_pos hapos hb
  haveI := isProbabilityMeasure_gammaMeasure he0 hr
  haveI : IsProbabilityMeasure (μ.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  apply ext_of_laplace _ (ae_pos_gamma he0 hr)
  · intro n
    rw [integral_map hY.aemeasurable (by fun_prop), gamma_laplace he0 hr (Nat.cast_nonneg n)]
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0
      simp
      rw [div_self hr.ne']
      simp
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have h1 := hC n hn'
      have hΦpos : 0 < Φ n := Real.rpow_pos_of_pos (hpos n hn') e
      have h2 : lap μ Y 0 n = C / Φ n := by
        rw [eq_div_iff hΦpos.ne', h1]
      have hL : lap μ Y 0 n = ∫ ω, Real.exp (-(n * Y ω)) ∂μ := by simp [lap]
      rw [← hL, h2, hCa, hΦ]
      simp only
      rw [← Real.div_rpow ha (hpos n hn').le]
      congr 1
      have hb' := hb.ne'
      field_simp
  · exact (ae_map_iff hY.aemeasurable (measurableSet_lt measurable_const measurable_id)).2 hp


lemma identify_degenerate {Y : Ω → ℝ} (hY : Measurable Y) (hp : ∀ᵐ ω ∂μ, 0 < Y ω) (a : ℝ)
    (ha : 0 < a) (hratio : ∀ s : ℝ, 0 < s → lap μ Y 1 s / lap μ Y 0 s = 1 / a) :
    ∃ c : ℝ, Y =ᵐ[μ] fun _ => c := by
  have hL0 : ∀ s : ℝ, 0 < s → 0 < lap μ Y 0 s := fun s hs => lap_pos hY hp 0 hs
  set Φ : ℝ → ℝ := fun s => Real.exp (s / a) with hΦ
  have dL : ∀ s : ℝ, 0 < s → HasDerivAt (lap μ Y 0) (-((fun _ => 1 / a) s * lap μ Y 0 s)) s := by
    intro s hs
    have h := lap_hasDerivAt (μ := μ) hY hp 0 hs
    have hr := hratio s hs
    rw [div_eq_iff (hL0 s hs).ne'] at hr
    have : lap μ Y (0 + 1) s = 1 / a * lap μ Y 0 s := by simpa using hr
    rw [this] at h
    exact h
  have dΦ : ∀ s : ℝ, 0 < s → HasDerivAt Φ ((fun _ => 1 / a) s * Φ s) s := by
    intro s hs
    have h1 : HasDerivAt (fun s : ℝ => s / a) (1 / a) s := by
      simpa using (hasDerivAt_id s).div_const a
    have := h1.exp
    convert this using 1
    ring
  obtain ⟨C, hC⟩ := ratio_const dL dΦ
  have hlim1 := tendsto_lap_zero (μ := μ) hY hp
  have hlim2 : Tendsto Φ (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt Φ 0 := by simp only [hΦ]; fun_prop
    have := hc.tendsto
    simp only [hΦ, zero_div, Real.exp_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hlim3 := hlim1.mul hlim2
  rw [one_mul] at hlim3
  have hlim4 : Tendsto (fun s => lap μ Y 0 s * Φ s) (𝓝[>] 0) (𝓝 C) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hC s hs).symm
  have hC1 : C = 1 := tendsto_nhds_unique hlim4 hlim3
  haveI : IsProbabilityMeasure (μ.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  have hmap : μ.map Y = Measure.dirac (a⁻¹) := by
    apply ext_of_laplace
    · exact (ae_map_iff hY.aemeasurable (measurableSet_lt measurable_const measurable_id)).2 hp
    · have : ∀ᵐ x ∂(Measure.dirac (a⁻¹)), 0 < x := by
        rw [ae_dirac_eq]
        exact eventually_pure.2 (inv_pos.2 ha)
      exact this
    · intro n
      rw [integral_map hY.aemeasurable (by fun_prop), integral_dirac]
      rcases Nat.eq_zero_or_pos n with h0 | hn
      · subst h0; simp
      · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
        have h1 := hC n hn'
        rw [hC1] at h1
        have hL : lap μ Y 0 n = ∫ ω, Real.exp (-(n * Y ω)) ∂μ := by simp [lap]
        rw [← hL]
        have : lap μ Y 0 n = (Φ n)⁻¹ := by
          exact eq_inv_of_mul_eq_one_left h1
        rw [this, hΦ]
        simp only
        rw [← Real.exp_neg]
        congr 1
  refine ⟨a⁻¹, ?_⟩
  have : ∀ᵐ x ∂(μ.map Y), x = a⁻¹ := by
    rw [hmap, ae_dirac_eq]; exact eventually_pure.2 rfl
  exact ae_of_ae_map hY.aemeasurable this

end TuriMath.LukacsProportionSum
