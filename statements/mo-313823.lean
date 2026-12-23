import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Fintype.Sum
import Mathlib.SetTheory.Cardinal.Finite

/-!
Source: https://mathoverflow.net/questions/313823

Use a binary-encoded Boolean formula as the family index and take P to be
its truth table predicate on assignments, evaluated on demand. Points carry
the family index as well as their assignment and a one-bit tag. Rotation on
the first copy and toggling the tag at satisfying assignments take polynomial
time per generator. The free group on two generators is fixed across the
family. There is one orbit, while subtracting the known assignment count
from its size gives the number of satisfying assignments. This is a metric
counting reduction; membership in #P follows by guessing a tagged point
and checking validity. Hardness of the constant orbit count under such
reductions would imply FP = #P.
-/
namespace OMA.S_mo_313823

abbrev Points {n : ℕ} (P : Fin (n+1) → Bool) :=
  Fin (n+1) ⊕ {x : Fin (n+1) // P x = true}

def toggle {n} (P : Fin (n+1) → Bool) : Points P → Points P
  | .inl x => if h : P x = true then .inr ⟨x,h⟩ else .inl x
  | .inr x => .inl x.val

def togglePerm {n} (P : Fin (n+1) → Bool) : Equiv.Perm (Points P) where
  toFun := toggle P
  invFun := toggle P
  left_inv := by
    rintro (x|⟨x,h⟩)
    · by_cases h : P x = true <;> simp [toggle,h]
    · simp [toggle,h]
  right_inv := by
    rintro (x|⟨x,h⟩)
    · by_cases h : P x = true <;> simp [toggle,h]
    · simp [toggle,h]

def rotate {n} (P : Fin (n+1) → Bool) : Equiv.Perm (Points P) :=
  Equiv.sumCongr (finRotate (n+1)) (Equiv.refl _)

def act {n} (P : Fin (n+1) → Bool) : FreeGroup Bool →* Equiv.Perm (Points P) :=
  FreeGroup.lift fun b => if b then togglePerm P else rotate P

theorem main : ∀ (n : ℕ) (P : Fin (n+1) → Bool),
    (∀ x y : Points P, ∃ w : FreeGroup Bool, act P w x = y) ∧
    Nat.card (Points P) = (n+1) + (Finset.univ.filter fun x => P x = true).card := by
  sorry

end OMA.S_mo_313823
