import OMAStatements.S_mo_254912

open Finset OMA.S_mo_254912

theorem OMA.solution : type_of% @OMA.S_mo_254912.main := by
  intro n
  have dot (a b : Fin n → Fin 2) :
      (univ.filter (fun i => a i = 1 ∧ b i = 1)).card =
        ∑ i, (a i).val * (b i).val := by
    rw [card_filter]
    apply sum_congr rfl
    intro i _
    generalize a i = x, b i = y
    revert x y
    decide
  rw [card_filter]
  apply Fintype.sum_equiv (pack n)
  intro g
  have h : sameNeighborhoodCounts g ↔
      adjacency g * (adjacency g).transpose = (adjacency g).transpose * adjacency g := by
    rw [← Matrix.ext_iff]
    unfold sameNeighborhoodCounts
    refine forall₂_congr fun p q => ?_
    rw [dot (g p) (g q), dot (fun i => g i p) (fun i => g i q)]
    rfl
  simp [contribution, h]
