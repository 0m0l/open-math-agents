import OMAStatements.S_mo_282155
import Mathlib.Tactic.Ring

open OMA.S_mo_282155

theorem OMA.solution : type_of% @OMA.S_mo_282155.main := by
  constructor
  · intro n df α β H s t q p v w hH hd
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [fiberFlow]
    · simp [fiberFlow, add_smul, add_assoc, add_comm, add_left_comm]
    · simp [fiberFlow, ← hd q]
    · have h :
          (∑ i, v.1 i * (t * ∑ j, H i j * w.1 j)) =
          ∑ i, (t * ∑ j, H i j * v.1 j) * w.1 i := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [hH j i]
        ring
      simp only [sympForm, fiberFlowDeriv, mul_add, add_mul, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, h]
      ring
    · simp [sympForm, Finset.sum_neg_distrib]
  · intro A D F G hA hD hI hF hG hP
    apply sub_eq_zero.mp
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hA (hD.intervalIntegrable)]
    have hz : Set.EqOn D (fun _ => (0 : ℝ)) (Set.uIcc (0 : ℝ) 1) := by
      intro t ht
      rw [hI t ht, intervalIntegral.integral_eq_sub_of_hasDerivAt (hF t ht)
        ((hG t ht).intervalIntegrable), hP t ht, sub_self]
    rw [intervalIntegral.integral_congr hz]
    simp
