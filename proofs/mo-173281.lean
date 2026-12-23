import OMAStatements.S_mo_173281
import Mathlib

/-!
Part 1 is a direct group computation: both sides equal u*u*u*v*u⁻¹*v.
Part 2: take f = g = conjugation by u = of true, v = of false, w = u*v. These generators do
not commute: their images under the map to Perm (Fin 3) sending them to swap 0 1 and swap 1 2
do not commute.
-/

theorem OMA.solution : type_of% @OMA.S_mo_173281.main := by
  refine ⟨fun G _ u v => ?_, MulAut.conj (FreeGroup.of true), MulAut.conj (FreeGroup.of true),
    FreeGroup.of true, FreeGroup.of false, FreeGroup.of true * FreeGroup.of false,
    Commute.refl _, ?_, ?_⟩
  · simp only [OMA.S_mo_173281.solves, MulAut.conj_apply]
    group
  · simp only [OMA.S_mo_173281.solves, MulAut.conj_apply]
    group
  intro h
  have h2 := congrArg (FreeGroup.lift (fun b : Bool =>
    if b then Equiv.swap (0 : Fin 3) 1 else Equiv.swap (1 : Fin 3) 2)) h.eq
  rw [map_mul, map_mul, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of] at h2
  exact absurd h2 (by decide)
