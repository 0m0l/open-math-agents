import OMAStatements.S_mo_49479
import Mathlib.Tactic.FinCases

namespace Unipotent49479

variable {R : Type} [CommRing R]

def U (a : R) : Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨!![1, a; 0, 1], by simp [Matrix.det_fin_two]⟩

lemma inj : Function.Injective (U (R := R)) := by
  intro a b h
  exact congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) R => M 0 1) h

lemma zero : U (0 : R) = 1 := by
  apply Subtype.ext
  change (!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) R) = 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma add (a b : R) : U (a + b) = U a * U b := by
  apply Subtype.ext
  change (!![1, a + b; 0, 1] : Matrix (Fin 2) (Fin 2) R) =
    !![1, a; 0, 1] * !![1, b; 0, 1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

def phi : Multiplicative R →* Matrix.SpecialLinearGroup (Fin 2) R where
  toFun x := U x.toAdd
  map_one' := zero
  map_mul' x y := add x.toAdd y.toAdd

end Unipotent49479

open Unipotent49479

theorem OMA.solution : type_of% @OMA.S_mo_49479.main := by
  constructor
  · intro R _
    refine ⟨phi, ?_, fun _ => rfl, ?_⟩
    · intro x y h
      have he : x.toAdd = y.toAdd := inj h
      exact congrArg Multiplicative.ofAdd he
    · intro a n
      rw [← map_pow]
      change !![1, (Multiplicative.ofAdd a ^ n).toAdd; 0, 1] = _
      rw [toAdd_pow, nsmul_eq_mul]
      rfl
  · intro G R _ _ ψ
    constructor
    · rintro ⟨ρ, h⟩
      have e (g : G) : ρ g = U (ψ g) := Subtype.ext (h g)
      constructor
      · apply inj
        rw [← e, map_one, Unipotent49479.zero]
      · intro g k
        apply inj
        rw [← e, map_mul, e, e, Unipotent49479.add]
    · rintro ⟨h1, hm⟩
      refine ⟨{ toFun := fun g => U (ψ g)
                map_one' := by rw [h1, Unipotent49479.zero]
                map_mul' := fun g k => by rw [hm, Unipotent49479.add] }, fun _ => rfl⟩
