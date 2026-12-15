import OMAStatements.S_mo_320771

/-!
@pq321's five-row example has a stronger obstruction. The first two columns of
*every* upper triangular matrix vanish on any row outside the first two.
Each translate of rows 0 and 2 contains such a row. OpenAI Codex and @follperson
formalized this matrix-independent obstruction for the same two-element order.
-/
namespace OMA.CyclicMinors
open OMA.S_mo_320771

private def rows : Fin 2 → Fin 5 := ![0,2]

theorem zero_minor {K : Type} [Field K] (A : Matrix (Fin 5) (Fin 5) K)
    (upper : ∀ i j, j < i → A i j = 0) (s : Fin 5) :
    (minor A rows (k := 2) (by decide) (by decide) s).det = 0 := by
  have outside : ∀ t : Fin 5, ∃ i : Fin 2, ∀ j : Fin 2,
      j.val < (shiftRow t (rows i)).val := by decide
  obtain ⟨i,hi⟩ := outside s
  exact Matrix.det_eq_zero_of_row_eq_zero i (fun j => upper _ _ (hi j))

theorem refute : ¬ (type_of% @OMA.S_mo_320771.main) := by
  intro claim
  have up (i j : Fin 5) (h : j < i) : (1 : Matrix (Fin 5) (Fin 5) ℚ) i j = 0 := by
    simp [ne_of_gt h]
  obtain ⟨s,hs⟩ := claim ℚ 5 2 (by decide) 1 rows (by simp) up (by simp)
    (by change ∀ i j, rows i = rows j → i=j; decide)
    (by decide) ⟨2,by decide,by decide,by intro _ i _ _ _ hi; omega,fun _ _ h _ => h⟩
    (by unfold aperiodic; decide) 2 (by decide) (by decide)
  exact hs (zero_minor 1 up s)

end OMA.CyclicMinors

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_320771.main) := OMA.CyclicMinors.refute
