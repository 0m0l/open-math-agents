import Mathlib

namespace OMA.S_mo_476344

/-- The `n × n` square grid graph on `Fin n × Fin n`, where two vertices are adjacent
iff they differ by `1` in one coordinate and agree in the other. -/
def squareGridGraph (n : ℕ) : SimpleGraph (Fin n × Fin n) where
  Adj u v :=
    (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) ∨
    (u.2 = v.2 ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val))
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
    · exact Or.inl ⟨h1.symm, Or.inr h2⟩
    · exact Or.inl ⟨h1.symm, Or.inl h2⟩
    · exact Or.inr ⟨h1.symm, Or.inr h2⟩
    · exact Or.inr ⟨h1.symm, Or.inl h2⟩⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ <;> omega⟩

open Classical in
/-- The Tutte polynomial `T_G(x, y) ∈ ℤ[x, y]` of a finite simple graph `G`,
defined via the rank-nullity expansion
`∑_{A ⊆ E(G)} (x - 1)^(c(A) - c(E(G))) (y - 1)^(|A| + c(A) - |V|)`. -/
noncomputable def tuttePoly {V : Type*} [Fintype V] (G : SimpleGraph V) :
    MvPolynomial (Fin 2) ℤ :=
  let E := G.edgeFinset
  let c (A : Finset (Sym2 V)) : ℕ :=
    Nat.card (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).ConnectedComponent
  ∑ A ∈ E.powerset,
    (MvPolynomial.X 0 - 1) ^ (c A - c E) *
    (MvPolynomial.X 1 - 1) ^ (A.card + c A - Fintype.card V)

/-- Exact Tutte polynomials of the `1 × 1` and `2 × 2` square grid graphs:
`T_{G_{1×1}}(x, y) = 1` and `T_{G_{2×2}}(x, y) = x^3 + x^2 + x + y`. -/
theorem main :
    tuttePoly (squareGridGraph 1) = 1 ∧
    tuttePoly (squareGridGraph 2) =
      MvPolynomial.X 0 ^ 3 + MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 + MvPolynomial.X 1 := by
  sorry

end OMA.S_mo_476344
