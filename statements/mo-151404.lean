import Mathlib

/-!
# The Tits group and the derived Ree family

Source: https://mathoverflow.net/questions/151404

The question asks for a structural reason to include the Tits group in the Ree family.
Derek Holt's comment identifies the derived subgroup of the smallest Ree group. We prove
that this construction selects the Tits subgroup at `n = 0` and the whole Ree group at
`n > 0`. We also verify that the Tits group is not isomorphic to any of the original
Ree groups. The count of sporadic groups depends on the choice of family convention.

`Ree n` represents `²F₄(2^(2*n+1))`, and `T` represents its simple index-two subgroup
at `n = 0`. We take the order and simplicity facts for these groups as hypotheses.
For the Ree group order formula see Theorem 1 of Robert A. Wilson's construction:
https://webspace.maths.qmul.ac.uk/r.a.wilson/pubs_files/ReeF4alg.pdf
-/

namespace OMA.S_mo_151404

/-- The order of the Ree group of type `²F₄` over the field of size `2^(2*n+1)`. -/
def reeOrder (n : ℕ) : ℕ :=
  let q := 2 ^ (2 * n + 1)
  q ^ 12 * (q ^ 6 + 1) * (q ^ 4 - 1) * (q ^ 3 + 1) * (q - 1)

theorem main :
    ∀ (Ree : ℕ → Type) [∀ n, Group (Ree n)] (T : Subgroup (Ree 0)),
      (∀ n, Nat.card (Ree n) = reeOrder n) →
      T.index = 2 → IsSimpleGroup T → (¬ IsMulCommutative T) →
      (∀ n, IsSimpleGroup (Ree (n + 1)) ∧ ¬ IsMulCommutative (Ree (n + 1))) →
      commutator (Ree 0) = T ∧
        (∀ n, commutator (Ree (n + 1)) = ⊤) ∧
        (∀ n, IsEmpty (T ≃* Ree n)) := by
  sorry

end OMA.S_mo_151404
