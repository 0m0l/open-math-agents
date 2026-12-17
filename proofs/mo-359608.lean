import OMAStatements.S_mo_359608
import Mathlib

namespace OMA.MO359608

open OMA.S_mo_359608

open OMA.S_mo_359608

theorem main' : 
    ∀ (k V : Type) [CommRing k] [AddCommGroup V] [Module k V],
      (∀ v : V, ExteriorAlgebra.ι k v * ExteriorAlgebra.ι k v = 0) ∧
      (∀ v w : V, ExteriorAlgebra.ι k v * ExteriorAlgebra.ι k w =
        -(ExteriorAlgebra.ι k w * ExteriorAlgebra.ι k v)) ∧
      (∀ (n : ℕ) (v : Fin n → V) (σ : Equiv.Perm (Fin n)),
        (List.ofFn (fun i => ExteriorAlgebra.ι k (v (σ i)))).prod =
          (Equiv.Perm.sign σ : ℤ) • (List.ofFn (fun i => ExteriorAlgebra.ι k (v i))).prod)
    := by
  intro k V _ _ _
  refine ⟨fun v => ExteriorAlgebra.ι_sq_zero v, ?_, ?_⟩
  · intro v w
    exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap v w)
  · intro n v σ
    have h := (ExteriorAlgebra.ιMulti k n (M := V)).map_perm v σ
    rw [ExteriorAlgebra.ιMulti_apply, ExteriorAlgebra.ιMulti_apply] at h
    exact h

end OMA.MO359608

theorem OMA.solution : type_of% @OMA.S_mo_359608.main := by
  exact OMA.MO359608.main'
