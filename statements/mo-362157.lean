import Mathlib

/-!
# $SL_2(\mathbb{Z}_p)$ extension of a local field

Source: https://mathoverflow.net/questions/362157 (user141691, 4 June 2020)
Credit: @sobrien032

Question (MathOverflow 362157).
Let $G$ be an arbitrary open group of $SL_2(\mathbb{Z}_p)$ and $K$ be a finite
extension of $\mathbb{Q}_p$. Can we construct a Galois extension field $E$ of $K$
such that $\text{Gal}(E/K)\cong G$?

`main` states the universal existence claim in the question.

Conventions:
* `p` ranges over all primes. `ℚ_[p]` and `ℤ_[p]` are Mathlib's p-adic field and
  ring of integers. `SL(2, ℤ_[p])` uses the topology induced by its matrix entries.
  An open group means an `OpenSubgroup` with its induced topology.
* The algebra structure and `FiniteDimensional ℚ_[p] K` make `K` a finite field
  extension of `ℚ_[p]`. The algebra structure on `E` specifies its embedding of `K`.
  `IsGalois K E` allows infinite algebraic Galois extensions.
* In the p-adic Lie group context, the isomorphism is an isomorphism of topological
  groups. `≃ₜ*` uses the Krull topology on the Galois group and the subgroup
  topology on `G`.
* The request to construct `E` is stated as existence. The reference to the
  broader p-adic Lie group setting provides context and imposes no further condition.
-/

open scoped Padic MatrixGroups

namespace OMA.S_mo_362157

universe u

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [Algebra ℚ_[p] K],
      FiniteDimensional ℚ_[p] K → ∀ G : OpenSubgroup (SL(2, ℤ_[p])),
        ∃ (E : Type u) (_ : Field E) (_ : Algebra K E),
          IsGalois K E ∧ Nonempty ((E ≃ₐ[K] E) ≃ₜ* G) := by
  sorry

end OMA.S_mo_362157
