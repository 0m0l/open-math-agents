import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Order.Partition.Finpartition
import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# Three fragments have five partitions (Dobiński's formula for `B₃`)

Source: https://arxiv.org/abs/2406.03800, Example `exm: notation of partitions` (S. Barthel and
F. Buccoliero, "Constructing embedded surfaces for cellular embeddings of leveled spatial
graphs").

The example considers three fragments `A, B, C` (`N = 3`) and states that there are
`e⁻¹ ∑_{m ≥ 0} m³/m! = 5` partitions of them, listing `P₁ = {{A},{B},{C}}`,
`P₂ = {{A},{B,C}}`, `P₃ = {{B},{A,C}}`, `P₄ = {{C},{A,B}}`, `P₅ = {{A,B,C}}`, whose numbers of
blocks are `J(1) = 3`, `J(2) = J(3) = J(4) = 2`, `J(5) = 1`.

Stated here: (1) `e⁻¹ · ∑' m, m³/m! = 5` (as `Real.exp (-1) * tsum`); (2) the partitions of the
three-element set `Fin 3` (Mathlib's `Finpartition` of `Finset.univ`) number `5`; (3) their
numbers of blocks form the multiset `{3, 2, 2, 2, 1}`.

Credit: @yhay81

Not stated here: the abstract's results on embedded surfaces of leveled spatial graphs, and the
labelling counts `2^{J(i)}` of the same example.
-/

namespace OMA.S_arxiv_2406_03800

theorem main :
    Real.exp (-1) * (∑' m : ℕ, (m : ℝ) ^ 3 / (m.factorial : ℝ)) = 5 ∧
    Fintype.card (Finpartition (Finset.univ : Finset (Fin 3))) = 5 ∧
    (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin 3)))).val.map
        (fun P => P.parts.card) = {3, 2, 2, 2, 1} := by
  sorry

end OMA.S_arxiv_2406_03800
