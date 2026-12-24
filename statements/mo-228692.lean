import Mathlib

/-!
# Must normalizing field outer automorphisms divide the dimension?

Source: https://mathoverflow.net/questions/228692

Let `p ≥ 5` be a prime, `q = p^f` a power of `p`, and `H` an absolutely irreducible quasisimple
subgroup of `G = GL(n, q)` such that `T = H / Z(H)` is a simple group of Lie type defined over a
field of characteristic `p`. Let `N` be the normalizer of `H` in `G` and `Z` be the center of `G`.
The question asks whether the `p`-part of `|N / HZ|` must divide the `p`-part of `n`.

For `p ≥ 5` and `q = p^f`, the group `SL(2, F_q)` is quasisimple with simple central quotient
`PSL(2, F_q)` of Lie type `A_1(q)` in characteristic `p`. Accordingly, the statement below tests
the question on subgroups `H ≤ GL(n, F)` isomorphic to `SL(2, F)` for finite fields `F` of size
`p^f`: a refutation of this specialization refutes the general question.
-/

namespace OMA.S_mo_228692

/-- A subgroup `H ≤ GL(n, F)` is absolutely irreducible if, after base change to every field
extension `L / F`, the natural module `L^n` has no proper nonzero `H`-invariant `L`-subspace. -/
def IsAbsolutelyIrreducible {n : ℕ} {F : Type} [Field F]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) F)) : Prop :=
  ∀ (L : Type) [Field L] [Algebra F L] (W : Submodule L (Fin n → L)),
    (∀ g ∈ H, ∀ v ∈ W, (g.val.map (algebraMap F L)).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤

/-- For every prime `p ≥ 5`, finite field `F` of order `p^f` (`f > 0`), `n > 0`, and absolutely
irreducible subgroup `H ≤ GL(n, F)` isomorphic to `SL(2, F)`, the `p`-part of `|N_G(H) / H Z(G)|`
divides the `p`-part of `n`. -/
theorem main :
    ∀ (p f n : ℕ) [Fact (Nat.Prime p)], 5 ≤ p → 0 < f → 0 < n →
      ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = p ^ f →
      ∀ (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) F)),
        IsAbsolutelyIrreducible H →
        Nonempty (H ≃* Matrix.SpecialLinearGroup (Fin 2) F) →
        p ^ (((H ⊔ Subgroup.center (Matrix.GeneralLinearGroup (Fin n) F)).subgroupOf
          (Subgroup.normalizer (H : Set (Matrix.GeneralLinearGroup (Fin n) F)))).index.factorization p) ∣
          p ^ (n.factorization p) := by
  sorry

end OMA.S_mo_228692
