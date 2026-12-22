import Mathlib

/-!
# When a permutation generates the center of its centralizer

Source: https://mathoverflow.net/questions/191347
Credit: Hamid (MathOverflow question).

In a symmetric group, the centralizer splits into wreath-product
factors indexed by cycle lengths. The factors for lengths greater than
one contribute diagonal cyclic groups to the center. Two fixed points
contribute an additional factor of order two. Thus equality holds when
there are not exactly two fixed points and the distinct nontrivial
cycle lengths are pairwise coprime.

For prime-order permutations in an alternating group, the even
subgroup condition gives the additional exceptions stated below.
-/

namespace OMA.S_mo_191347

def centralizerCenter {G : Type} [Group G] (x : G) : Subgroup G :=
  let C := Subgroup.centralizer ({x} : Set G)
  (Subgroup.center C).map C.subtype

def fixedCount {n : ℕ} (x : Equiv.Perm (Fin n)) : ℕ :=
  n - x.support.card

theorem main :
    (∀ (n : ℕ) (x : Equiv.Perm (Fin n)),
      centralizerCenter x = Subgroup.zpowers x ↔
        fixedCount x ≠ 2 ∧ (x.cycleType.toFinset : Set ℕ).Pairwise Nat.Coprime) ∧
    (∀ (n p : ℕ) (x : alternatingGroup (Fin n)), Nat.Prime p → orderOf x = p →
      let m := x.val.cycleType.card
      let f := fixedCount x.val
      centralizerCenter x = Subgroup.zpowers x ↔
        ¬ (m = 2 ∧ f ≤ 1) ∧ ¬ (p ≠ 2 ∧ m = 1 ∧ f = 3)) := by
  sorry

end OMA.S_mo_191347
