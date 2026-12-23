import OMAStatements.S_mo_87132
import Mathlib

namespace OMA.MO87132

open OMA.S_mo_87132

open OMA.S_mo_87132

theorem main' : 
    ∀ (k : Type) [Field k] (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
          (Z : Submodule k V) (B : Submodule k Z),
        ¬ Nonempty ((Z ⧸ B) ≃ₗ[k] TensorProduct (Polynomial k) (Polynomial k) (Polynomial k))
    := by
  intro k _ V _ _ _ Z B
  rintro ⟨e⟩
  have f : TensorProduct (Polynomial k) (Polynomial k) (Polynomial k) ≃ₗ[k] Polynomial k :=
    (TensorProduct.rid (Polynomial k) (Polynomial k)).restrictScalars k
  exact Polynomial.not_finite (Module.Finite.equiv (e.trans f))

end OMA.MO87132

theorem OMA.solution : type_of% @OMA.S_mo_87132.main := by
  exact OMA.MO87132.main'
