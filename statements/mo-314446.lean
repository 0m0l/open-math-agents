import Mathlib

/-!
# Induced Homomorphism on Cohomology of Symmetric Group 3

Source: https://mathoverflow.net/questions/314446
Credit: @kent234535

For the symmetric group $S_3$ and an inclusion $i : \mathbb{Z}/3\mathbb{Z} \hookrightarrow S_3$,
the induced homomorphism on integral group cohomology
$$i^* : H^n(S_3, \mathbb{Z}) \to H^n(\mathbb{Z}/3\mathbb{Z}, \mathbb{Z})$$
is non-trivial for all $n = 4k$ with $k > 0$.

Formalization notes:
* $S_3$ is modeled as `Equiv.Perm (Fin 3)` and $\mathbb{Z}/3\mathbb{Z}$ as
  `Multiplicative (ZMod 3)`.
* We state the result universally for every injective group homomorphism
  `i : Multiplicative (ZMod 3) →* Equiv.Perm (Fin 3)` (for instance, sending
  `1` to the 3-cycle `c[0, 1, 2]`).
* Integral cohomology with trivial coefficients is `groupCohomology (Rep.trivial ℤ G ℤ) n`,
  and the induced pullback map along `i` is `groupCohomology.map i (𝟙 _) (4 * k)`.
-/

namespace OMA.S_mo_314446

open CategoryTheory

theorem main :
    ∀ (i : Multiplicative (ZMod 3) →* Equiv.Perm (Fin 3)),
      Function.Injective i →
      ∀ k : ℕ, 0 < k →
        groupCohomology.map (A := Rep.trivial ℤ (Equiv.Perm (Fin 3)) ℤ) i (𝟙 _) (4 * k) ≠ 0 := by
  sorry

end OMA.S_mo_314446
