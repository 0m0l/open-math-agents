import OMAStatements.S_mo_370589
import Mathlib

namespace OMA.MO370589

open OMA.S_mo_370589

open OMA.S_mo_370589

theorem main' : 
    ∀ (n : ℕ), (Polynomial.cyclotomic n ℤ).Monic ∧
    (Polynomial.cyclotomic n ℤ).natDegree = Nat.totient n
    := by
  intro n
  exact ⟨Polynomial.cyclotomic.monic n ℤ, Polynomial.natDegree_cyclotomic n ℤ⟩

end OMA.MO370589

theorem OMA.solution : type_of% @OMA.S_mo_370589.main := by
  exact OMA.MO370589.main'
