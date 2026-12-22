import OMAStatements.S_oeis_a331625

/-! Two equal factors carrying divisor count q can be merged on the
earlier base when the later prime exceeds the q-th power of the earlier one. -/

namespace OMA.R_oeis_a331625_R1

open OMA.S_oeis_a331625

/-- Merging the pair makes a strictly smaller witness of the same divisor count. -/
def H1 : Prop := ∀ n : ℕ, 0 < n →
  (let w := n.primeFactorsList.reverse
   ∃ i j : Fin w.length, i ≠ j ∧ w.get i = w.get j ∧
     Nat.nth Nat.Prime i ^ w.get i < Nat.nth Nat.Prime j) → Exceptional n

/-- There are arbitrarily late blocks, of any prescribed length, of divisor
counts admitting the separated pair. This only concerns the ordinary prime
factors of the integers in the block. -/
def H2 : Prop := ∀ h L : ℕ, 0 < h → ∃ k : ℕ, L < k ∧ ∀ t < h,
  let w := (k+t).primeFactorsList.reverse
  ∃ i j : Fin w.length, i ≠ j ∧ w.get i = w.get j ∧
    Nat.nth Nat.Prime i ^ w.get i < Nat.nth Nat.Prime j

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a331625.main := by
  intro mergePair blocks h hh
  apply Set.infinite_of_forall_exists_gt
  intro L
  obtain ⟨k,hk,run⟩ := blocks h L hh
  exact ⟨k,fun i hi => mergePair (k+i) (by omega) (run i hi),hk⟩

end OMA.R_oeis_a331625_R1

