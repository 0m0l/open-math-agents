import Mathlib

/-!
# Vanishing of `P([θ, θ] / 2)` for invariant polynomials on a Lie algebra

Source: https://mathoverflow.net/questions/406159 (claim (1) in the answer by score 2).

The answer states that for any `𝔤`-invariant polynomial `P`, the evaluation
`P((1/2)[θ, θ])` vanishes in the Chevalley--Eilenberg cochain complex `C^*(𝔤)`, where
`θ ∈ C^1(𝔤, 𝔤)` is the Maurer--Cartan form (`θ(x) = x`).

Conventions:
- Over any commutative ring `R` and any `R`-Lie algebra `L`, a degree-`k` (`k ≥ 1`)
  `ad`-invariant polynomial corresponds (via polarization in characteristic `0`) to a
  `k`-multilinear map `P : MultilinearMap R (fun _ : Fin k => L) R` satisfying infinitesimal
  `ad`-invariance:
  `∀ (z : L) (x : Fin k → L), ∑ i : Fin k, P (Function.update x i ⁅z, x i⁆) = 0`.
  (Symmetry of `P` is not even needed for the vanishing.)
- The Maurer--Cartan curvature 2-cochain `(1/2)[θ, θ] ∈ C^2(𝔤, 𝔤)` evaluates on `(x, y)` to
  `⁅x, y⁆` (up to the global factor `1/2`, which does not affect vanishing of the degree-`2k`
  exterior product).
- Evaluating `P(⁅-, -⁆, ..., ⁅-, -⁆)` as a `2k`-alternating cochain on `v : Fin (2 * k) → L`
  gives `∑ σ : Equiv.Perm (Fin (2 * k)), Equiv.Perm.sign σ • P (fun j => ⁅v (σ (2j)), v (σ (2j+1))⁆)`.
- This does not formalize Chevalley's theorem, claim (2) of the answer, or the vanishing of the
  2-shifted Poisson bracket on `H^*(𝔤)` asked in the question body.

Credit: @yhay81
-/

namespace OMA.S_mo_406159

/-- Vanishing of `P(½[θ, θ])` in the Chevalley--Eilenberg complex: for any `ad`-invariant
`k`-multilinear form `P` (`k ≥ 1`) on an `R`-Lie algebra `L`, the antisymmetrization of
`P(⁅v₀, v₁⁆, ..., ⁅v_{2k-2}, v_{2k-1}⁆)` over all permutations of `Fin (2 * k)` is zero. -/
theorem main :
    ∀ {R : Type*} {L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
      (k : ℕ), 1 ≤ k →
      ∀ (P : MultilinearMap R (fun _ : Fin k => L) R),
        (∀ (z : L) (x : Fin k → L), ∑ i : Fin k, P (Function.update x i ⁅z, x i⁆) = 0) →
        ∀ (v : Fin (2 * k) → L),
          ∑ σ : Equiv.Perm (Fin (2 * k)),
            (Equiv.Perm.sign σ : ℤ) •
              P (fun j : Fin k =>
                ⁅v (σ ⟨2 * j.val, by omega⟩), v (σ ⟨2 * j.val + 1, by omega⟩)⁆) = 0 := by
  sorry

end OMA.S_mo_406159
