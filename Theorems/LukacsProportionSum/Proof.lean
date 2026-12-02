import Theorems.LukacsProportionSum.A
import Theorems.LukacsProportionSum.Equiv
import Theorems.LukacsProportionSum.Forward
import Theorems.LukacsProportionSum.Backward

/-!
# Lukacs's proportion-sum independence theorem: the proof (Euler)

* (⇐) `backward`: for independent gamma variables with a common scale, the pair `(W, P)` has the
  product law, by a shift and a rescaling of the integral and a Tonelli swap (`Change.lean`).
* (⇒) `forward`: independence of `W` and `P` gives `E[Yᵢ^k e^{-sW}] = E[P^k] E[W^k e^{-sW}]`;
  with `k = 1, 2` this is a pair of identities for the Laplace transforms `Lᵢ(s) = E e^{-sYᵢ}`
  which reduce (`Ode.lean`) to `-Lᵢ'/Lᵢ = γᵢ/(a+bs)`. For `b > 0` this is a gamma transform and
  the law is recovered by uniqueness of the Laplace transform (`Uniq.lean`); `b = 0` would make
  `Y₁` constant.
-/

namespace TuriMath.LukacsProportionSum

open MeasureTheory ProbabilityTheory

theorem main : A.Statement := by
  intro Ω _ μ _ Y₁ Y₂ m₁ m₂ p₁ p₂ n₁ n₂ hI
  constructor
  · intro hWP
    exact forward Y₁ Y₂ m₁ m₂ p₁ p₂ n₁ hI hWP
  · rintro ⟨a, b, θ, ha, hb, hθ, e₁, e₂⟩
    exact backward μ Y₁ Y₂ m₁ m₂ hI a b θ ha hb hθ ((law_iff μ Y₁ m₁ a θ hθ).1 e₁)
      ((law_iff μ Y₂ m₂ b θ hθ).1 e₂)

end TuriMath.LukacsProportionSum
