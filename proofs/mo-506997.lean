import OMAStatements.S_mo_506997
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506997.main) := by
  rintro ⟨φ₁, φ₂, h⟩
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod,
    Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod] at h
  have h2 : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_eq_fintype_card]; rfl
  have h60 : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    rw [Nat.card_eq_fintype_card]
    have := two_mul_card_alternatingGroup (α := Fin 5)
    rw [Fintype.card_perm, Fintype.card_fin] at this
    simp only [Nat.factorial] at this
    omega
  rw [h2, h60] at h
  norm_num at h
