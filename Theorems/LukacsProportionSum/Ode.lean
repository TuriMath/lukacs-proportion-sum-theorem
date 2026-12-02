import Mathlib

/-!
# The differential-equation step of Lukacs's theorem (Euler)

Pure real analysis: if `L i`, `M i`, `N i` (`i = 1, 2`) are positive on `(0,∞)` with
`L' = -M`, `M' = -N`, and satisfy the two moment identities coming from the independence of
`W` and `P`, then `M₁/L₁ = 1/(a+bs)` and `M₂/L₂ = c/(a+bs)`.
-/

open Filter Topology

namespace TuriMath.LukacsProportionSum

lemma const_of_hasDerivAt_zero {f : ℝ → ℝ} (h : ∀ s : ℝ, 0 < s → HasDerivAt f 0 s) :
    ∃ a, ∀ s : ℝ, 0 < s → f s = a := by
  have hd : DifferentiableOn ℝ f (Set.Ioi 0) := fun s hs => (h s hs).differentiableAt.differentiableWithinAt
  obtain ⟨a, ha⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi hd
    (fun s hs => (h s hs).deriv)
  exact ⟨a, fun s hs => ha s hs⟩

lemma ode_core (L₁ L₂ M₁ M₂ N₁ N₂ : ℝ → ℝ) (p q : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hqp : q < p)
    (hL₁ : ∀ s, 0 < s → 0 < L₁ s) (hL₂ : ∀ s, 0 < s → 0 < L₂ s)
    (hM₁ : ∀ s, 0 < s → 0 < M₁ s) (hM₂ : ∀ s, 0 < s → 0 < M₂ s)
    (dL₁ : ∀ s, 0 < s → HasDerivAt L₁ (-M₁ s) s) (dL₂ : ∀ s, 0 < s → HasDerivAt L₂ (-M₂ s) s)
    (dM₁ : ∀ s, 0 < s → HasDerivAt M₁ (-N₁ s) s) (dM₂ : ∀ s, 0 < s → HasDerivAt M₂ (-N₂ s) s)
    (F1 : ∀ s, 0 < s → (1 - p) * M₁ s * L₂ s = p * L₁ s * M₂ s)
    (F2 : ∀ s, 0 < s → N₁ s * L₂ s = q * (N₁ s * L₂ s + 2 * M₁ s * M₂ s + L₁ s * N₂ s)) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ (∀ s, 0 < s → 0 < a + b * s) ∧
      ∀ s, 0 < s → M₁ s / L₁ s = 1 / (a + b * s) ∧ M₂ s / L₂ s = ((1 - p) / p) / (a + b * s) := by
  set c : ℝ := (1 - p) / p with hc
  have hp : p ≠ 0 := hp0.ne'
  have hpq : 0 < p - q := by linarith
  -- g₁ = M₁/L₁
  have hg : ∀ (L M N : ℝ → ℝ), (∀ s, 0 < s → 0 < L s) → (∀ s, 0 < s → HasDerivAt L (-M s) s) →
      (∀ s, 0 < s → HasDerivAt M (-N s) s) → ∀ s, 0 < s →
      HasDerivAt (fun t => M t / L t) ((M s / L s) ^ 2 - N s / L s) s := by
    intro L M N hL dL dM s hs
    have h := (dM s hs).div (dL s hs) (hL s hs).ne'
    convert h using 1
    have := (hL s hs).ne'
    field_simp
    ring
  have hg1 := hg L₁ M₁ N₁ hL₁ dL₁ dM₁
  have hg2 := hg L₂ M₂ N₂ hL₂ dL₂ dM₂
  -- g₂ = c g₁
  have hrel : ∀ s, 0 < s → M₂ s / L₂ s = c * (M₁ s / L₁ s) := by
    intro s hs
    have h1 := (hL₁ s hs).ne'
    have h2 := (hL₂ s hs).ne'
    have := F1 s hs
    rw [hc]
    field_simp
    linarith
  have hderiv : ∀ s, 0 < s → (M₂ s / L₂ s) ^ 2 - N₂ s / L₂ s =
      c * ((M₁ s / L₁ s) ^ 2 - N₁ s / L₁ s) := by
    intro s hs
    have h1 := ((hg1 s hs).const_mul c)
    have h2 : HasDerivAt (fun t => M₂ t / L₂ t) (c * ((M₁ s / L₁ s) ^ 2 - N₁ s / L₁ s)) s := by
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hs] with t ht
      exact hrel t ht
    exact (hg2 s hs).unique h2
  -- second moment identity: N₁/L₁ = κ g₁²
  have hn : ∀ s, 0 < s → N₁ s / L₁ s = (q * c / (p - q)) * (M₁ s / L₁ s) ^ 2 := by
    intro s hs
    have h1 := (hL₁ s hs).ne'
    have h2 := (hL₂ s hs).ne'
    have f2 := F2 s hs
    have hr := hrel s hs
    have hd := hderiv s hs
    set x := M₁ s / L₁ s with hx
    set n := N₁ s / L₁ s with hn1
    set n2 := N₂ s / L₂ s with hn2
    set y := M₂ s / L₂ s with hy
    have key : n = q * (n + 2 * x * y + n2) := by
      rw [hn1, hn2, hx, hy]
      field_simp
      linarith
    rw [hr] at hd
    rw [hr] at key
    have hn2' : n2 = c ^ 2 * x ^ 2 - c * x ^ 2 + c * n := by
      rw [hy] at *; nlinarith [hd]
    rw [hn2'] at key
    have hc1 : 1 + c = 1 / p := by rw [hc]; field_simp; ring
    have : (p - q) * n = q * c * x ^ 2 := by
      have e : n = q * ((1 + c) * n + (c + c ^ 2) * x ^ 2) := by linear_combination key
      have e2 : (1 + c) * p = 1 := by rw [hc1]; field_simp
      have e3 : p * n = q * ((1 + c) * p * n + (c + c ^ 2) * p * x ^ 2) := by
        calc p * n = p * (q * ((1 + c) * n + (c + c ^ 2) * x ^ 2)) := by rw [← e]
          _ = _ := by ring
      rw [e2] at e3
      have e4 : (c + c ^ 2) * p = c := by
        have : (c + c ^ 2) * p = c * ((1 + c) * p) := by ring
        rw [this, e2, mul_one]
      rw [e4] at e3
      linarith
    field_simp
    linarith
  -- ODE for g₁
  set κ := q * c / (p - q) with hκ
  have hode : ∀ s, 0 < s → HasDerivAt (fun t => M₁ t / L₁ t) ((1 - κ) * (M₁ s / L₁ s) ^ 2) s := by
    intro s hs
    have := hg1 s hs
    rw [hn s hs] at this
    convert this using 1; ring
  have hgpos : ∀ s, 0 < s → 0 < M₁ s / L₁ s := fun s hs => div_pos (hM₁ s hs) (hL₁ s hs)
  -- h = 1/g₁ has constant derivative
  have hh : ∀ s, 0 < s → HasDerivAt (fun t => 1 / (M₁ t / L₁ t) + (1 - κ) * t) 0 s := by
    intro s hs
    have h1 := ((hode s hs).inv (hgpos s hs).ne')
    have h2 := h1.add (((hasDerivAt_id s).const_mul (1 - κ)))
    simp only [id, mul_one] at h2
    convert h2 using 1
    · ext t; simp
    · have := (hgpos s hs).ne'
      generalize M₁ s / L₁ s = x at this ⊢
      field_simp
      ring
  obtain ⟨a, ha⟩ := const_of_hasDerivAt_zero hh
  set b := κ - 1 with hb
  have hform : ∀ s, 0 < s → 1 / (M₁ s / L₁ s) = a + b * s := by
    intro s hs
    have : 1 / (M₁ s / L₁ s) + (1 - κ) * s = a := ha s hs
    rw [hb]; linarith
  have hpos : ∀ s, 0 < s → 0 < a + b * s := by
    intro s hs
    rw [← hform s hs]
    exact one_div_pos.2 (hgpos s hs)
  have hb0 : 0 ≤ b := by
    by_contra hneg
    replace hneg := not_le.mp hneg
    have hs : 0 < (1 + |a|) / (-b) := div_pos (by positivity) (by linarith)
    have h := hpos _ hs
    have hbne : b ≠ 0 := hneg.ne
    have e : b * ((1 + |a|) / (-b)) = -(1 + |a|) := by field_simp
    rw [e] at h
    linarith [le_abs_self a]
  have ha0 : 0 ≤ a := by
    by_contra hneg
    replace hneg := not_le.mp hneg
    have hs : 0 < -a / (2 * (|b| + 1)) := div_pos (by linarith) (by positivity)
    have h := hpos _ hs
    have h1 : b * (-a / (2 * (|b| + 1))) ≤ |b| * (-a / (2 * (|b| + 1))) :=
      mul_le_mul_of_nonneg_right (le_abs_self b) hs.le
    have h2 : |b| * (-a / (2 * (|b| + 1))) ≤ -a / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [abs_nonneg b]
    linarith
  refine ⟨a, b, ha0, hb0, hpos, fun s hs => ⟨?_, ?_⟩⟩
  · rw [← hform s hs]; field_simp
  · rw [hrel s hs, ← hform s hs]; field_simp

end TuriMath.LukacsProportionSum
