import Mathlib

/-!
# Laplace-type transforms `s ↦ E[Y^k e^{-sY}]` of a positive random variable (Euler)
-/

open MeasureTheory Filter Topology

namespace TuriMath.LukacsProportionSum

lemma pow_exp_le {r : ℝ} (hr : 0 < r) {y : ℝ} (hy : 0 ≤ y) (m : ℕ) :
    y ^ m * Real.exp (-(r * y)) ≤ (m.factorial : ℝ) / r ^ m := by
  have h := Real.pow_div_factorial_le_exp (r * y) (by positivity) m
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  rw [div_le_iff₀ hf] at h
  have h2 : y ^ m * r ^ m ≤ Real.exp (r * y) * m.factorial := by
    rw [← mul_pow, mul_comm y r]; exact h
  rw [le_div_iff₀ (by positivity)]
  calc y ^ m * Real.exp (-(r * y)) * r ^ m = (y ^ m * r ^ m) * Real.exp (-(r * y)) := by ring
    _ ≤ (Real.exp (r * y) * m.factorial) * Real.exp (-(r * y)) := by gcongr
    _ = m.factorial := by rw [mul_right_comm, ← Real.exp_add]; simp

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- `E[Y^k e^{-sY}]`. -/
noncomputable def lap (μ : Measure Ω) (Y : Ω → ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  ∫ ω, Y ω ^ k * Real.exp (-(s * Y ω)) ∂μ

lemma lap_integrable {Y : Ω → ℝ} (hY : Measurable Y) (hp : ∀ᵐ ω ∂μ, 0 < Y ω) (k : ℕ)
    {s : ℝ} (hs : 0 < s) : Integrable (fun ω => Y ω ^ k * Real.exp (-(s * Y ω))) μ := by
  refine Integrable.mono' (integrable_const ((k.factorial : ℝ) / s ^ k)) (by fun_prop) ?_
  filter_upwards [hp] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_exp_le hs hω.le k

lemma lap_pos {Y : Ω → ℝ} (hY : Measurable Y) (hp : ∀ᵐ ω ∂μ, 0 < Y ω) (k : ℕ)
    {s : ℝ} (hs : 0 < s) : 0 < lap μ Y k s := by
  unfold lap
  rw [integral_pos_iff_support_of_nonneg_ae]
  · have : Function.support (fun ω => Y ω ^ k * Real.exp (-(s * Y ω))) =ᵐ[μ] Set.univ := by
      filter_upwards [hp] with ω hω
      simp [Function.mem_support, hω.ne']
    rw [measure_congr this]; simp
  · filter_upwards [hp] with ω hω
    simp only [Pi.zero_apply]; positivity
  · exact lap_integrable hY hp k hs

lemma lap_hasDerivAt {Y : Ω → ℝ} (hY : Measurable Y) (hp : ∀ᵐ ω ∂μ, 0 < Y ω) (k : ℕ)
    {s : ℝ} (hs : 0 < s) : HasDerivAt (lap μ Y k) (-lap μ Y (k + 1) s) s := by
  have hs2 : 0 < s / 2 := by linarith
  have hnh : Set.Ioi (s / 2) ∈ 𝓝 s := Ioi_mem_nhds (by linarith)
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun x ω => Y ω ^ k * Real.exp (-(x * Y ω)))
    (F' := fun x ω => -(Y ω ^ (k + 1) * Real.exp (-(x * Y ω))))
    (x₀ := s) (s := Set.Ioi (s / 2)) hnh
    (Eventually.of_forall fun x => by fun_prop)
    (lap_integrable hY hp k hs) (by fun_prop)
    (bound := fun _ => ((k + 1).factorial : ℝ) / (s / 2) ^ (k + 1))
    ?_ (integrable_const _) ?_
  · have h2 := this.2
    simp only [integral_neg] at h2
    exact h2
  · filter_upwards [hp] with ω hω x hx
    have hx' : s / 2 < x := hx
    rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc Y ω ^ (k + 1) * Real.exp (-(x * Y ω))
        ≤ Y ω ^ (k + 1) * Real.exp (-(s / 2 * Y ω)) := by
          gcongr
      _ ≤ _ := pow_exp_le hs2 hω.le (k + 1)
  · refine Eventually.of_forall fun ω x _ => ?_
    have h1 : HasDerivAt (fun x : ℝ => -(x * Y ω)) (-Y ω) x := by
      have := ((hasDerivAt_id x).mul_const (Y ω)).neg
      rw [one_mul] at this
      exact this
    have h2 := (h1.exp).const_mul (Y ω ^ k)
    convert h2 using 1
    rw [pow_succ]; ring


lemma tendsto_lap_zero {Y : Ω → ℝ} (hY : Measurable Y) (hp : ∀ᵐ ω ∂μ, 0 < Y ω) :
    Tendsto (fun s => lap μ Y 0 s) (𝓝[>] 0) (𝓝 1) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := 𝓝[>] (0:ℝ))
    (F := fun s ω => Y ω ^ 0 * Real.exp (-(s * Y ω))) (f := fun _ => (1 : ℝ))
    (bound := fun _ => (1 : ℝ))
    (Eventually.of_forall fun s => by fun_prop) ?_ (integrable_const _) ?_
  · have e : (fun s => lap μ Y 0 s) = fun n => ∫ a, Real.exp (-(n * Y a)) ∂μ := by
      ext s; simp [lap]
    rw [e]; simpa using h
  · filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards [hp] with ω hω
    have hs' : 0 < s := hs
    simp only [pow_zero, one_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [Real.exp_le_one_iff]
    nlinarith
  · refine Eventually.of_forall fun ω => ?_
    have : Tendsto (fun s : ℝ => Real.exp (-(s * Y ω))) (𝓝 0) (𝓝 (Real.exp (-(0 * Y ω)))) :=
      (by fun_prop : Continuous fun s : ℝ => Real.exp (-(s * Y ω))).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds

end TuriMath.LukacsProportionSum
