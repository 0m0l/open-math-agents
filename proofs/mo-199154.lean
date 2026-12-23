import OMAStatements.S_mo_199154
import Mathlib
-- Credit: @pankajarm

namespace OMA.X283w2A

open Matrix OMA.S_mo_199154

lemma first_eq {K X : Type} [Field K] [Fintype X] [DecidableEq X] {n : ℕ}
    (g : Equiv.Perm X) (W : Matrix (Fin n) (Fin n) K) :
    first g W = ((Finset.univ.filter fun x => g x = x).card : K) * W.trace := by
  unfold first
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

lemma second_eq {K X : Type} [Field K] [Fintype X] [DecidableEq X]
    (g : Equiv.Perm X) (n : ℕ) :
    second g n K = ((Finset.univ.filter fun x => g x = x).card : K) * n := by
  unfold second
  rw [Matrix.trace, Fintype.sum_prod_type]
  simp only [Matrix.diag, Matrix.of_apply, Prod.mk.injEq, and_true]
  simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 3
  ext x; simp [eq_comm]

lemma res {K X : Type} [Field K] [CharZero K] [Fintype X] [DecidableEq X]
    (g : Equiv.Perm X) (n : ℕ) (W : (Matrix (Fin n) (Fin n) K)ˣ) :
      (first g W.val = second g n K ↔ (∀ x, g x ≠ x) ∨ W.val.trace = (n : K)) ∧
      first g (1 : Matrix (Fin n) (Fin n) K) = second g n K := by
  refine ⟨?_, ?_⟩
  · rw [first_eq, second_eq]
    constructor
    · intro h
      rcases mul_eq_mul_left_iff.mp h with h | h
      · exact Or.inr h
      · left
        intro x hx
        have : (Finset.univ.filter fun x => g x = x).card = 0 := by exact_mod_cast h
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at this
        exact this (Finset.mem_univ x) hx
    · rintro (h | h)
      · have : (Finset.univ.filter fun x => g x = x) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun x _ => h x
        simp [this]
      · rw [h]
  · rw [first_eq, second_eq, Matrix.trace_one, Fintype.card_fin]

end OMA.X283w2A

theorem OMA.solution : type_of% @OMA.S_mo_199154.main := by
  refine ⟨fun K X _ _ _ _ g n W => OMA.X283w2A.res g n W, fun K _ _ => ?_⟩
  refine ⟨-1, ?_, ?_, ?_⟩
  · rw [OMA.X283w2A.first_eq]; simp
  · rw [OMA.X283w2A.second_eq]; simp
  · rw [OMA.X283w2A.first_eq, OMA.X283w2A.second_eq]; simp
    norm_num
