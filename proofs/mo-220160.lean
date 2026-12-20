import OMAStatements.S_mo_220160
import Mathlib
open Finset Nat

open OMA.S_mo_220160

namespace OMA.P_mo_220160

theorem A_le {N : ℕ} (n : Fin N → ℕ) (hn : Function.Injective n) (v : ℤ) : A n v ≤ N := by
  unfold A
  calc (univ.filter fun p : Fin N × Fin N => p.1 ≠ p.2 ∧ (n p.1 : ℤ) - n p.2 = v).card
      ≤ (univ : Finset (Fin N)).card := by
        refine card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _) ?_
        intro p hp q hq hpq
        simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hp hq
        have h2 : (n p.2 : ℤ) = n q.2 := by rw [hpq] at hp; linarith [hp.2, hq.2]
        have : p.2 = q.2 := hn (by exact_mod_cast h2)
        exact Prod.ext hpq this
    _ = N := by simp

theorem sum_A {N : ℕ} (n : Fin N → ℕ) : ∑ v ∈ diffs n, A n v ≤ N * N := by
  have h := card_eq_sum_card_fiberwise
    (s := univ.filter fun p : Fin N × Fin N => p.1 ≠ p.2) (t := diffs n)
    (f := fun p => (n p.1 : ℤ) - n p.2) (fun p hp => mem_image_of_mem _ hp)
  have e : ∀ v, A n v = ((univ.filter fun p : Fin N × Fin N => p.1 ≠ p.2).filter
      fun p => (n p.1 : ℤ) - n p.2 = v).card := by
    intro v; unfold A; rw [filter_filter]
  rw [sum_congr rfl fun v _ => e v, ← h]
  calc _ ≤ (univ : Finset (Fin N × Fin N)).card := card_filter_le _ _
    _ = N * N := by simp

end OMA.P_mo_220160

open OMA.P_mo_220160 in
theorem OMA.solution : type_of% @OMA.S_mo_220160.main := by
  intro N n _ hn
  calc ∑ v ∈ diffs n, A n v ^ 2 ≤ ∑ v ∈ diffs n, N * A n v := by
        refine sum_le_sum fun v _ => ?_
        rw [sq]; exact mul_le_mul_right _ (A_le n hn v)
    _ = N * ∑ v ∈ diffs n, A n v := by rw [mul_sum]
    _ ≤ N * (N * N) := mul_le_mul_left _ (sum_A n)
    _ = N ^ 3 := by ring
