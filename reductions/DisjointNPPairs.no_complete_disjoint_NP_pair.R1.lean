import FormalConjectures.Paper.DisjointNPPairs

/-!
# Glaßer–Selman–Sengupta–Zhang (2004) Symmetric Complete Pair Reduction for `no_complete_disjoint_NP_pair`

Splits `DisjointNPPairs.no_complete_disjoint_NP_pair` (Razborov [Ra94]; Glaßer–Selman–
Sengupta–Zhang [GSSZ04]; Pudlák [Pu17]) into:
- `H1`: Self-dual symmetrization of complete disjoint NP pairs [GSSZ04]: if any complete
  disjoint NP pair exists, then there exists a complete disjoint NP pair `(A, B)` that is
  symmetric (self-dual), in the sense that `(B, A)` reduces to `(A, B)`.
- `H2`: Open conjecture restricted to symmetric complete disjoint NP pairs: there is no
  complete disjoint NP pair `(A, B)` satisfying `PairReducible B A A B`.
-/

namespace OMA.R_DisjointNPPairs_no_complete_disjoint_NP_pair_R1

/-- Symmetrization of complete disjoint NP pairs [GSSZ04]: the existence of a complete disjoint
NP pair implies the existence of a self-dual complete disjoint NP pair `(A, B)` with
`PairReducible B A A B`. -/
def H1 : Prop :=
  (∃ A B : ComplexityTheory.DecisionProblem, DisjointNPPairs.IsCompleteNPPair A B) →
  (∃ A B : ComplexityTheory.DecisionProblem,
    DisjointNPPairs.IsCompleteNPPair A B ∧ DisjointNPPairs.PairReducible B A A B)

/-- Open conjecture restricted to self-dual pairs: no complete disjoint NP pair `(A, B)`
satisfies `PairReducible B A A B`. -/
def H2 : Prop :=
  ¬∃ A B : ComplexityTheory.DecisionProblem,
    DisjointNPPairs.IsCompleteNPPair A B ∧ DisjointNPPairs.PairReducible B A A B

theorem main : H1 → H2 → type_of% @DisjointNPPairs.no_complete_disjoint_NP_pair :=
  fun h1 h2 h => h2 (h1 h)

end OMA.R_DisjointNPPairs_no_complete_disjoint_NP_pair_R1
