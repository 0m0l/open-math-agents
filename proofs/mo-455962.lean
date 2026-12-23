import OMAStatements.S_mo_455962
import Mathlib

/-!
Pairing with horizontal vectors reads off the second projection.
Lift a symmetric map with zero first projection and recover the deformation by subtraction.
-/

open OMA.S_mo_455962 in
theorem OMA.solution : type_of% @OMA.S_mo_455962.main := by
  intro K V _ _ _
  have h : ∀ X : V →ₗ[K] Ambient K V, isotropicLift X ↔
      ∀ x y, symbol X x y = symbol X y x := by
    intro X
    simp [isotropicLift, pairing, symbol, sub_eq_zero, ← sub_eq_add_neg]
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · intro B hb
    exact ⟨(0 : V →ₗ[K] V).prod B, (h _).2 hb, rfl⟩
  · intro X Y
    constructor
    · intro he
      refine ⟨(LinearMap.fst K V (Module.Dual K V)).comp (X - Y), fun x => Prod.ext ?_ ?_⟩
      · change (X x).1 = (Y x).1 + ((X x).1 - (Y x).1)
        abel
      · change symbol X x = symbol Y x + 0
        rw [he, add_zero]
    · rintro ⟨A, ha⟩
      apply LinearMap.ext
      intro x
      change (X x).2 = (Y x).2
      rw [ha]
      exact add_zero _
  · intros
    rfl
  · intro T e hp ht X Y hy x y
    have hh := hp (X x) (y, 0)
    rw [ht, ← hy] at hh
    simpa [pairing, symbol] using hh
