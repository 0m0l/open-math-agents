import OMAStatements.S_arxiv_2506_19675
import Mathlib

/-!
Proof by computation in S_4 (24 elements, element orders 1, 2, 3, 4 with 1, 9, 8, 6 elements).
For the divisors k = 1, 2, 3, 4, 6, 8, 12, 24 of 24 the Frobenius sets have 1, 10, 9, 16, 18, 16, 24, 24
elements, so the local breadths are 1, 5, 3, 4, 3, 2, 2, 1 and the global breadth is 5 (at k = 2).
Then 24 ≤ 5 * 6 = 30.
-/

namespace OMA.P2506
open OMA.S_arxiv_2506_19675

theorem card24 : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by
  rw [Fintype.card_perm]; rfl

theorem c1 : (frobeniusSet (Equiv.Perm (Fin 4)) 1).card = 1 := by decide +kernel
theorem c2 : (frobeniusSet (Equiv.Perm (Fin 4)) 2).card = 10 := by decide +kernel
theorem c3 : (frobeniusSet (Equiv.Perm (Fin 4)) 3).card = 9 := by decide +kernel
theorem c4 : (frobeniusSet (Equiv.Perm (Fin 4)) 4).card = 16 := by decide +kernel
theorem c6 : (frobeniusSet (Equiv.Perm (Fin 4)) 6).card = 18 := by decide +kernel
theorem c8 : (frobeniusSet (Equiv.Perm (Fin 4)) 8).card = 16 := by decide +kernel
theorem c12 : (frobeniusSet (Equiv.Perm (Fin 4)) 12).card = 24 := by decide +kernel
theorem c24 : (frobeniusSet (Equiv.Perm (Fin 4)) 24).card = 24 := by decide +kernel

theorem divs : Nat.divisors 24 = {1, 2, 3, 4, 6, 8, 12, 24} := by decide

theorem breadth : globalBreadth (Equiv.Perm (Fin 4)) = 5 := by
  unfold globalBreadth
  apply le_antisymm
  · apply Finset.sup'_le
    intro k hk
    rw [card24, divs] at hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [localBreadth, c1, c2, c3, c4, c6, c8, c12, c24] <;> norm_num
  · have h2 : 2 ∈ Nat.divisors (Fintype.card (Equiv.Perm (Fin 4))) := by
      rw [card24, divs]; simp
    refine le_trans ?_ (Finset.le_sup' _ h2)
    simp only [localBreadth, c2]; norm_num

end OMA.P2506

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_19675.main := by
  refine ⟨OMA.P2506.breadth, ?_⟩
  unfold OMA.S_arxiv_2506_19675.InClassH
  rw [OMA.P2506.breadth, OMA.P2506.card24]
  norm_num
