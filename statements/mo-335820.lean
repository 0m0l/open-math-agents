import Mathlib

namespace OMA.S_mo_335820

/-- Given a cochain complex of `R`-modules `(M, d)` and a family of submodules `K n ≤ M n`
(representing differential forms vanishing on a distribution `D`), the family
`S n = K n ⊓ (K (n + 1)).comap (d n)` forms a subcomplex, and when `K` is closed under `d`
(integrable distribution), `S n = K n` for all `n`. -/
theorem main :
    ∀ (R : Type) [CommRing R] (M : ℕ → Type)
      [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)]
      (d : ∀ n, M n →ₗ[R] M (n + 1))
      (_hd : ∀ n x, d (n + 1) (d n x) = 0)
      (K : ∀ n, Submodule R (M n)),
      (∀ n x, x ∈ K n ⊓ (K (n + 1)).comap (d n) →
        d n x ∈ K (n + 1) ⊓ (K (n + 2)).comap (d (n + 1))) ∧
      ((∀ n x, x ∈ K n → d n x ∈ K (n + 1)) →
        ∀ n, K n ⊓ (K (n + 1)).comap (d n) = K n) := by
  sorry

end OMA.S_mo_335820
