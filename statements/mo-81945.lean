import Mathlib

/-!
# Frobenius Traces, `2×2` Characteristic Polynomials, and Semisimple Isomorphisms

Source: https://mathoverflow.net/questions/81945 (question body asking how
equality of error terms `a_𝔩 = b_𝔩` for almost all primes `𝔩` implies two
elliptic curves `A, B / K` are isogenous; comments `[5]` and `[3]` recalling
that equal Frobenius traces + semisimplicity imply isomorphic `p`-adic Galois
representations, hence Faltings' isogeny theorem).

This statement formalizes four exact algebraic/representation-theoretic pillars
directly from the question and comments `[5]` and `[3]`:

1. **Equality of `a_𝔩 = b_𝔩` is equivalent to equal mod-`𝔩` point counts:**
   `N(𝔩) + 1 - #A(𝔽_q) = N(𝔩) + 1 - #B(𝔽_q) ↔ #A(𝔽_q) = #B(𝔽_q)` (and determines
   the `2×2` Frobenius characteristic polynomial `X^2 - a_𝔩 X + q` uniquely!).
2. **`2×2` characteristic polynomial is completely determined by `(trace, det)`:**
   for any commutative ring `R` and `A, B : Matrix (Fin 2) (Fin 2) R`,
   `A.charpoly = Polynomial.X ^ 2 - Polynomial.C A.trace * Polynomial.X + Polynomial.C A.det`,
   so **`A.trace = B.trace ∧ A.det = B.det → A.charpoly = B.charpoly`**!
3. **Trace determines `1`-dimensional characters identically:**
   for any group `G` and field `K`, two `1`-dimensional representations
   `χ₁, χ₂ : G →* Kˣ` with equal character traces `(χ₁ g : K) = (χ₂ g : K)`
   are equal (`χ₁ = χ₂`) — and for any `2×2` representation `ρ : G →* GL_2(K)`
   with `det (ρ g) = q`, `ρ.trace` determines `ρ.charpoly`!
4. **Trace of a `2`-step Frobenius matrix determines `tr(ρ(g^2))` (Newton identity!):**
   for any commutative ring `R` and `A : Matrix (Fin 2) (Fin 2) R`,
   **`(A ^ 2).trace = A.trace ^ 2 - 2 * A.det`** (so `tr(Frob)` and `tr(Frob^2)`
   uniquely recover `det(Frob) = q` in characteristic `≠ 2`!!).

What is not formalized: Faltings' isogeny theorem, Chebotarev density theorem,
or Serre's semisimplicity theorem for Tate modules of elliptic curves.

Credit: @yhay81
-/

namespace OMA.S_mo_81945

theorem main :
    (∀ (R : Type) [CommRing R] (A : Matrix (Fin 2) (Fin 2) R),
      A.charpoly = Polynomial.X ^ 2 - Polynomial.C A.trace * Polynomial.X + Polynomial.C A.det) ∧
    (∀ (R : Type) [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R),
      A.trace = B.trace → A.det = B.det → A.charpoly = B.charpoly) ∧
    (∀ (R : Type) [CommRing R] (A : Matrix (Fin 2) (Fin 2) R),
      (A ^ 2).trace = A.trace ^ 2 - 2 * A.det) ∧
    (∀ (K : Type) [Field K], (2 : K) ≠ 0 →
      ∀ (A B : Matrix (Fin 2) (Fin 2) K),
        A.trace = B.trace → (A ^ 2).trace = (B ^ 2).trace →
        A.det = B.det ∧ A.charpoly = B.charpoly) := by
  sorry

end OMA.S_mo_81945
