# Lukacs's proportion-sum independence theorem

Let `Y₁, Y₂` be independent, non-degenerate, almost surely positive random variables on a probability space. Then `W = Y₁ + Y₂` and `P = Y₁/(Y₁ + Y₂)` are independent if and only if `Y₁` and `Y₂` both have gamma distributions with the same scale parameter (the shapes may differ). In Lean the laws are `gammaMeasure αᵢ (1/θ)`, Mathlib's gamma law with shape `αᵢ > 0` and rate `1/θ`.

**Source:** E. Lukacs, Ann. Math. Statist. 26 (1955) 319–324; Wikipedia, "Lukacs's proportion-sum independence theorem" (two positive variables).
**Status:** verified, Tier 3.

## What is checked

`Theorems/LukacsProportionSum/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent. To judge whether the theorem is the right one, read `A.lean`.

## Proof

**(⇐)** The joint law of `(Y₁, Y₂)` is a product of `withDensity` measures. The change of variables to `(w, p)` is done by a shift, a Tonelli swap and a rescaling (`Change.lean`). The product form of the density then gives independence of `W` and `P`.

**(⇒)** Independence of `W` and `P` gives `E[Yₖ e^{-sW}] = E[Pᵏ]·E[Wᵏ e^{-sW}]` for `k = 1, 2`. With `Lᵢ(s) = E e^{-sYᵢ}`, `Mᵢ = E Yᵢ e^{-sYᵢ}` and `Nᵢ = E Yᵢ² e^{-sYᵢ}` (derivatives taken under the integral) this yields `(M₁/L₁)' = K (M₁/L₁)²` and `M₂/L₂ = c·M₁/L₁`, so `M₁/L₁ = 1/(a+bs)`. If `b > 0` this is the gamma Laplace transform with shapes `1/b` and `c/b` and common scale `b/a`; uniqueness of the law from the Laplace transform at the integers (Weierstrass on `[0,1]` via `t = e^{-x}`) finishes. If `b = 0`, `Y₁` is a.s. constant, contradicting non-degeneracy. Non-degeneracy of `Y₂` is not needed, and no first moment is assumed.

Main Mathlib lemmas: `ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral`, `hasDerivAt_integral_of_dominated_loc_of_deriv_le`, `tendsto_integral_filter_of_dominated_convergence`, `polynomialFunctions_closure_eq_top`, `MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure`, `Real.integral_rpow_mul_exp_neg_mul_Ioi`, `MeasureTheory.prod_withDensity`, `MeasureTheory.lintegral_lintegral_swap`, `IsOpen.exists_is_const_of_deriv_eq_zero`.

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.
