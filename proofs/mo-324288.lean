import OMAStatements.S_mo_324288
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_324288.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n μ hμ i j hij
    have hm : μ j ≤ μ i := hμ hij.le
    have hlt : (i : ℤ) < (j : ℤ) := by exact_mod_cast hij
    dsimp only; omega
  · intro n μ
    rw [Finset.sum_add_distrib]
    have hsum_rev : 2 * (∑ i : Fin n, ((n : ℤ) - 1 - (i : ℤ))) = (n : ℤ) * ((n : ℤ) - 1) := by
      have hbij : ∑ i : Fin n, ((n : ℤ) - 1 - (i : ℤ)) = ∑ i : Fin n, (i : ℤ) := by
        have h := Equiv.sum_comp Fin.revPerm (fun i : Fin n ↦ (i : ℤ))
        have hrev : ∀ i : Fin n, ((Fin.revPerm i : Fin n) : ℤ) = (n : ℤ) - 1 - (i : ℤ) := by
          intro i
          simp only [Fin.revPerm_apply, Fin.val_rev]
          have hi : i.val + 1 ≤ n := i.isLt
          omega
        rw [← h]; exact Finset.sum_congr rfl fun i _ ↦ (hrev i).symm
      have htot : ∑ i : Fin n, (((n : ℤ) - 1 - (i : ℤ)) + (i : ℤ)) = (n : ℤ) * ((n : ℤ) - 1) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
      rw [Finset.sum_add_distrib, ← hbij] at htot
      linarith
    linarith
  · intro n μ w hsd i
    have hrev : (i.rev : ℤ) = (n : ℤ) - 1 - (i : ℤ) := by
      have hi : i.val + 1 ≤ n := i.isLt
      change ((n - (i.val + 1) : ℕ) : ℤ) = (n : ℤ) - 1 - (i.val : ℤ)
      omega
    have hpair := hsd i
    omega
