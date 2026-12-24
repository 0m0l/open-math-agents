import Mathlib

/-!
Source: https://mathoverflow.net/questions/487672

The concrete claim is that for primes `r, ℓ`, with `k = 𝔽_(q^(rℓ))`, a generator
`α` of `𝔽_(q^ℓ)`, and `λ ∈ 𝔽_(q^r) ∖ 𝔽_q`, the endomorphism
`u = λ + τ^ℓ` of the Drinfeld module `φ_T = α + τ^r` has characteristic
polynomial `m_λ(X) - m_α(T)` on the Tate module at every prime other than
the characteristic of `φ`. Here `m_b` is the minimal polynomial of `b`
over `𝔽_q`, and `τ` is the `q`-power Frobenius. In particular the
determinant is the signed constant term of this polynomial.

We express the Tate characteristic polynomial through its reductions
modulo all positive powers of each allowed prime. The reduction of the
Tate module at level `π^n` is `φ[π^n]`. A tuple `e` is a basis of this
torsion module if it spans and its relations over `𝔽_q[T]` are exactly
the tuples with every entry divisible by `π^n`. The matrix in that basis
is represented by a matrix over `𝔽_q[T]`, reduced modulo `π^n` for its
characteristic polynomial. These reductions determine the polynomial
over the completion coefficient by coefficient.

The post also asks for a general way to compute determinants. The theorem
formalizes its concrete proposed formula.
-/

namespace OMA.S_mo_487672

open Polynomial

/-- The action of `b + τ^s` on the algebraic closure of the coefficient field. -/
noncomputable def operator {F K : Type} [Field F] [Fintype F] [Field K] [Algebra F K]
    (b : K) (s : ℕ) : Module.End F (AlgebraicClosure K) :=
  Algebra.lmul F (AlgebraicClosure K) (algebraMap K (AlgebraicClosure K) b) +
    ((FiniteField.frobeniusAlgHom F (AlgebraicClosure K)).toLinearMap : Module.End F _) ^ s

/-- Reduction of the proposed Tate characteristic polynomial at the torsion level `g`. -/
def hasTorsionCharpoly {F K : Type} [Field F] [Field K] [Algebra F K]
    (r : ℕ) (t u : Module.End F (AlgebraicClosure K)) (g : F[X]) (P : F[X][X]) : Prop :=
  ∃ (e : Fin r → AlgebraicClosure K) (M : Matrix (Fin r) (Fin r) F[X]),
    (∀ i, (aeval t g) (e i) = 0) ∧
    (∀ a : Fin r → F[X],
      (∑ i, (aeval t (a i)) (e i)) = 0 ↔ ∀ i, g ∣ a i) ∧
    (∀ x : AlgebraicClosure K, (aeval t g) x = 0 →
      ∃ a : Fin r → F[X], (∑ i, (aeval t (a i)) (e i)) = x) ∧
    (∀ j, u (e j) = ∑ i, (aeval t (M i j)) (e i)) ∧
    (M.charpoly.map (Ideal.Quotient.mk (Ideal.span {g}))) =
      P.map (Ideal.Quotient.mk (Ideal.span {g}))

theorem main :
    ∀ (F K : Type) [Field F] [Fintype F] [Field K] [Finite K] [Algebra F K]
      (r ℓ : ℕ), r.Prime → ℓ.Prime →
      Nat.card K = Fintype.card F ^ (r * ℓ) →
      ∀ α lam : K,
        α ^ (Fintype.card F ^ ℓ) = α →
        (∀ S : Subfield K, α ∈ S →
          ∀ b : K, b ^ (Fintype.card F ^ ℓ) = b → b ∈ S) →
        lam ^ (Fintype.card F ^ r) = lam →
        lam ∉ Set.range (algebraMap F K) →
        ∀ π : F[X], Irreducible π → ¬ π ∣ minpoly F α →
          ∀ n : ℕ,
            hasTorsionCharpoly r (operator α r) (operator lam ℓ) (π ^ (n + 1))
              ((minpoly F lam).map C - C (minpoly F α)) := by
  sorry

end OMA.S_mo_487672
