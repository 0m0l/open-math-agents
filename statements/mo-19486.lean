import Mathlib

/-!
# Finding a chromatic polynomial by polynomial fitting (rook's graphs)

Source: https://mathoverflow.net/questions/19486

Douglas S. Stones considers the `n × m` rook's graph `G_{n,m}` and its chromatic polynomial
`χ(G_{n,m}; x)`, noting that:

1. `G_{n,m}` is isomorphic both to the Cartesian product `K_n □ K_m` and to the line graph
   of the complete bipartite graph `K_{n,m}`;
2. `χ(G_{n,n}; n)` equals the number of Latin squares of order `n` (and in general
   `χ(G_{n,m}; k)` counts `n × m` generalized Latin rectangles over `k` symbols);
3. rather than using deletion-contraction (which is infeasible on dense rook's graphs),
   one can recover the entire chromatic polynomial `χ(G_{n,m}; x)` by polynomial fitting
   (interpolation) from enough small integer values of `x`.

This file formalizes the mathematical foundation of that approach for all `n, m`:
- `(completeBipartiteGraph (Fin n) (Fin m)).lineGraph ≃g rookGraph n m`;
- `numColorings (rookGraph n n) n` equals the number of Latin squares of order `n`;
- for `1 ≤ n` and `1 ≤ m`, there exists a unique integer polynomial `P : ℤ[X]` giving
  `numColorings (rookGraph n m) k` for every `k : ℕ`, with `P` monic of degree `n * m`,
  subleading coefficient `-|E(G_{n,m})| = -(n * m * (n + m - 2) / 2)`, vanishing on
  `0 ≤ k < max n m` and positive at `max n m`;
- exact polynomial fitting from small data points: any rational polynomial `Q : ℚ[X]`
  matching those a priori invariants (`Q` monic of degree `n * m`, subleading coefficient
  `-|E(G_{n,m})|`, vanishing on `0 ≤ k < max n m`) and matching `numColorings (rookGraph n m) k`
  at the `n * m - 1 - max n m` small values `max n m ≤ k < n * m - 1` must equal
  `P.map (Int.castRingHom ℚ)`.

Not stated here: the open-ended literature request asking for published examples where
polynomial fitting outperformed deletion-contraction.
-/

open scoped Polynomial

namespace OMA.S_mo_19486

/-- The `n × m` rook's graph `G_{n,m}`, defined as the Cartesian product `K_n □ K_m`. -/
def rookGraph (n m : ℕ) : SimpleGraph (Fin n × Fin m) :=
  SimpleGraph.boxProd (⊤ : SimpleGraph (Fin n)) (⊤ : SimpleGraph (Fin m))

/-- The number of proper `k`-colorings of a simple graph `G`. -/
noncomputable def numColorings {V : Type*} (G : SimpleGraph V) (k : ℕ) : ℕ :=
  Nat.card (G.Coloring (Fin k))

/-- An `n × n` array over `Fin n` is a Latin square if every row and every column
has pairwise distinct entries. -/
def IsLatinSquare (n : ℕ) (L : Fin n → Fin n → Fin n) : Prop :=
  (∀ i : Fin n, Function.Injective (L i)) ∧
  (∀ j : Fin n, Function.Injective fun i => L i j)

theorem main :
    (∀ n m : ℕ,
      Nonempty ((completeBipartiteGraph (Fin n) (Fin m)).lineGraph ≃g rookGraph n m)) ∧
    (∀ n : ℕ,
      numColorings (rookGraph n n) n =
        Nat.card {L : Fin n → Fin n → Fin n // IsLatinSquare n L}) ∧
    (∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
      ∃! P : ℤ[X],
        (∀ k : ℕ, P.eval (k : ℤ) = (numColorings (rookGraph n m) k : ℤ)) ∧
        P.Monic ∧
        P.natDegree = n * m ∧
        P.coeff (n * m - 1) = -((n * m * (n + m - 2) / 2 : ℕ) : ℤ) ∧
        (∀ k : ℕ, k < max n m → P.eval (k : ℤ) = 0) ∧
        0 < P.eval (max n m : ℤ) ∧
        (∀ Q : ℚ[X],
          Q.Monic →
          Q.natDegree = n * m →
          Q.coeff (n * m - 1) = -((n * m * (n + m - 2) / 2 : ℕ) : ℚ) →
          (∀ k : ℕ, k < max n m → Q.eval (k : ℚ) = 0) →
          (∀ k : ℕ, max n m ≤ k → k + 1 < n * m →
            Q.eval (k : ℚ) = (numColorings (rookGraph n m) k : ℚ)) →
          Q = P.map (Int.castRingHom ℚ))) := by
  sorry

end OMA.S_mo_19486
