import OMAStatements.S_mo_439875
import Mathlib

open OMA.S_mo_439875 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_439875.main) := by
  intro h
  let P : DiagramPair 4 := (![[1], [2], [3], [1, 1, 1]], ![[1], [2], [3], [2, 1, 1]])
  let v : Fin 3 → DiagramPair 4 :=
    ![(![[1], [2], [3], [3, 1]], ![[1], [2], [3], [3, 1]]),
      (![[1], [2], [3], [1, 1]], ![[1], [2], [3], [2, 2]]),
      (![[1], [2], [1, 1], [1, 1, 1, 1]], ![[1], [2], [2, 1], [1, 1, 1, 1]])]
  have hP : Admissible P := by unfold Admissible partitionRows; decide +kernel
  have hv : ∀ j, Admissible (v j) := by unfold Admissible partitionRows; decide +kernel
  have hinj : Function.Injective v := by decide +kernel
  have hne : ∀ j, v j ≠ P := by decide +kernel
  have hbal : OMA.S_mo_439875.Balanced P v ![1, 1, 1] := by unfold OMA.S_mo_439875.Balanced rowCount; decide +kernel
  have hgcd : Finset.univ.gcd (![1, 1, 1] : Fin 3 → ℕ) = 1 := by decide +kernel
  have hmin : Minimal P v := by
    intro b hb hb2
    have e1 := hb2 (false, 0)
    have e2 := hb2 (false, 2)
    simp [rowCount, P, v, Fin.sum_univ_three, Fin.sum_univ_four] at e1 e2
    have key : (b 0 : ℤ) = b 2 ∧ (b 1 : ℤ) = b 2 := by omega
    obtain ⟨j, hj⟩ := hb
    intro i
    fin_cases j <;> fin_cases i <;> simp at hj ⊢ <;> omega
  have := h.2 4 (by norm_num) P hP 3 (by norm_num) v hinj hv hne ![1, 1, 1]
    (by decide) hgcd hbal hmin
  omega
