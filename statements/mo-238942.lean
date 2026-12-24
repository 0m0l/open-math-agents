import Mathlib

/-!
# Chief factors and local formation

Source: https://mathoverflow.net/questions/238942
Credit: @kent234535

This is the underlined intermediate assertion in Corollary 3.2, not the
corollary's conclusion. The statement asks for a counterexample with
`p = 2`, the ambient formation consisting of all finite groups, and
`N = H` of odd order. This makes the c-supplementation assumptions
vacuous and the normal 2-complement of `N` equal to `H`. We take the
chief factor `H / 1`. Its conjugation action group is
`G / C_G(H)`. Since the local definition in the source is integrated,
failure of 2-nilpotence implies failure of membership in `F₁(q)`.
-/

namespace OMA.S_mo_238942

/-- A finite group is 2-nilpotent if it has a normal 2-complement. -/
def HasNormalTwoComplement (G : Type) [Group G] : Prop :=
  ∃ K : Subgroup G, ∃ hK : K.Normal,
    ¬ 2 ∣ Nat.card K ∧
      (letI := hK; IsPGroup 2 (G ⧸ K))

theorem main :
    ∃ (G : Type) (grp : Group G),
      letI := grp
      Finite G ∧ 2 ∣ Nat.card G ∧
      ∃ (H : Subgroup G) (_hH : H.Normal),
        ¬ 2 ∣ Nat.card H ∧ H ≠ ⊥ ∧
        (∀ K : Subgroup G, K.Normal → K ≤ H → K = ⊥ ∨ K = H) ∧
        ∃ (q : ℕ) (_hq : q.Prime),
          q ∣ Nat.card H ∧
          ∃ hC : (Subgroup.centralizer (H : Set G)).Normal,
            letI := hC
            ¬ HasNormalTwoComplement (G ⧸ Subgroup.centralizer (H : Set G)) := by
  sorry

end OMA.S_mo_238942
