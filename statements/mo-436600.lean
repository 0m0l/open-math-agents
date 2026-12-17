import Mathlib

/-!
# Existence of bivariate Hilbert polynomials for finitely generated bigraded modules

Source: https://mathoverflow.net/questions/436600
Asked on MathOverflow (2022).

Setup of the source. Let `k` be a field and `R = k[X_0, ..., X_n, Y_0, ..., Y_m]` be the
polynomial ring equipped with the standard `ℤ × ℤ`-bigrading where each `X_i` has bidegree
`(1, 0)` and each `Y_j` has bidegree `(0, 1)`. Given a finitely generated bigraded `R`-module
`M = ⨁_{(a,b) ∈ ℤ × ℤ} M_{a,b}`, the question asks concretely whether there exists a bivariate
polynomial `P ∈ ℚ[T, S]` such that `P(a, b) = dim_k M_{a,b}` for all sufficiently large
`a, b ∈ ℤ`.

Translation notes.
* `R` is represented as `MvPolynomial (Fin (n + 1) ⊕ Fin (m + 1)) k`, with `X_i = X (Sum.inl i)`
  of bidegree `(1, 0)` and `Y_j = X (Sum.inr j)` of bidegree `(0, 1)`.
* A bigraded `R`-module `(M, M_sub)` consists of a family of `k`-submodules `M_sub : ℤ × ℤ → Submodule k M`
  giving an internal direct sum decomposition `DirectSum.IsInternal M_sub` such that multiplying a
  homogeneous element of `R` of bidegree `(a₁, b₁)` by an element of `M_{a₂, b₂}` lands in
  `M_{a₁ + a₂, b₁ + b₂}`.
* We formalize the main concrete question of the post: existence of `P : MvPolynomial (Fin 2) ℚ`
  and thresholds `A, B : ℤ` such that for all `a ≥ A` and `b ≥ B`, `M_{a,b}` is finite-dimensional
  over `k` and `dim_k M_{a,b} = P(a, b)`.
-/

namespace OMA.S_mo_436600

/-- The `k`-subspace of `MvPolynomial (Fin p ⊕ Fin q) k` consisting of polynomials homogeneous of
bidegree `(a, b)`, where `Sum.inl i` has bidegree `(1, 0)` and `Sum.inr j` has bidegree `(0, 1)`. -/
def bidegSubmodule {p q : ℕ} (k : Type*) [Field k] (d : ℤ × ℤ) :
    Submodule k (MvPolynomial (Fin p ⊕ Fin q) k) where
  carrier := {f | ∀ c ∈ f.support,
    ((∑ i : Fin p, (c (Sum.inl i) : ℤ)), (∑ j : Fin q, (c (Sum.inr j) : ℤ))) = d}
  zero_mem' c hc := by simp at hc
  add_mem' {f g} hf hg c hc := by
    rcases Finset.mem_union.mp (MvPolynomial.support_add hc) with h | h
    · exact hf c h
    · exact hg c h
  smul_mem' r f hf c hc := hf c (Finsupp.support_smul hc)

/-- A `k`-compatible `ℤ × ℤ`-bigraded `R`-module structure on `M`. -/
structure IsBigradedModule {k : Type*} [Field k] (n m : ℕ)
    (M : Type*) [AddCommGroup M]
    [Module (MvPolynomial (Fin (n + 1) ⊕ Fin (m + 1)) k) M]
    [Module k M]
    (M_sub : ℤ × ℤ → Submodule k M) : Prop where
  decomp : DirectSum.IsInternal M_sub
  graded_smul : ∀ (a₁ b₁ a₂ b₂ : ℤ)
    (r : MvPolynomial (Fin (n + 1) ⊕ Fin (m + 1)) k),
    r ∈ bidegSubmodule (p := n + 1) (q := m + 1) k (a₁, b₁) →
    ∀ x ∈ M_sub (a₂, b₂), r • x ∈ M_sub (a₁ + a₂, b₁ + b₂)

theorem main :
    ∀ (k : Type) [Field k] (n m : ℕ)
      (M : Type) [AddCommGroup M]
      [Module (MvPolynomial (Fin (n + 1) ⊕ Fin (m + 1)) k) M]
      [Module k M]
      [IsScalarTower k (MvPolynomial (Fin (n + 1) ⊕ Fin (m + 1)) k) M]
      [Module.Finite (MvPolynomial (Fin (n + 1) ⊕ Fin (m + 1)) k) M]
      (M_sub : ℤ × ℤ → Submodule k M),
      IsBigradedModule n m M M_sub →
      ∃ (P : MvPolynomial (Fin 2) ℚ) (A B : ℤ),
        ∀ a ≥ A, ∀ b ≥ B,
          Module.Finite k (M_sub (a, b)) ∧
          (Module.finrank k (M_sub (a, b)) : ℚ) =
            MvPolynomial.eval ![(a : ℚ), (b : ℚ)] P := by
  sorry

end OMA.S_mo_436600
