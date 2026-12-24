import Mathlib

noncomputable section
namespace OMA.S_mo_475085
namespace WordChar

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Weight in simple coroot coordinates after applying the indicated lowering word. -/
def wt (A : Matrix ι ι ℤ) (l : ι → ℂ) : List ι → ι → ℂ
  | [] => l
  | i :: w => fun j => wt A l w j - (A i j : ℂ)

/-- Sum over deletions of one occurrence of i. The factor is the coroot
coordinate contributed by the suffix strictly to its right. -/
def cut (A : Matrix ι ι ℤ) (l : ι → ℂ) (i : ι) :
    List ι → (List ι → ℂ) → ℂ
  | [], _ => 0
  | j :: w, p => (if i = j then wt A l w j * p w else 0) +
      cut A l i w (fun u => p (j :: u))

/-- Finite sum of products over all successive matching deletions. -/
def entry (A : Matrix ι ι ℤ) (l : ι → ℂ) (r w : List ι) : ℂ :=
  (r.foldr (fun i p u => cut A l i u p) (fun _ => 1)) w

/-- The column rank of the explicit finite matrix at weight m. -/
def coeff (A : Matrix ι ι ℤ) (l m : ι → ℂ) (n : ℕ) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ (Set.range
    (fun w : {w : List.Vector ι n // wt A l w.val = m} =>
      fun r : List.Vector ι n => entry A l r.val w.val.val)))

def level (c l m : ι → ℂ) : ℕ :=
  ⌊(∑ j, (l j - m j) * c j).re⌋₊

variable {L M : Type} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup M]
  [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M]

def space (h : ι → L) (m : ι → ℂ) : Submodule ℂ M where
  carrier := {x | ∀ j, ⁅h j, x⁆ = m j • x}
  zero_mem' := by intro j; simp
  add_mem' := by intro x y hx hy j; rw [lie_add, hx j, hy j, smul_add]
  smul_mem' := by intro a x hx j; rw [lie_smul, hx j, smul_comm]

end WordChar
open WordChar

/-- The formal character, specified at every weight in simple coroot coordinates.
The height vector is obtained by solving A c = 1 once, independently of a and M.
No finite-dimensionality of the irreducible module is assumed. -/
theorem main :
    ∀ {ι L : Type} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L]
      [FiniteDimensional ℂ L] [LieAlgebra.IsSimple ℂ L]
      {H : LieSubalgebra ℂ L} (b : LieAlgebra.Basis ι H),
    ∃ c : ι → ℂ, (∀ i, ∑ j, (b.A i j : ℂ) * c j = 1) ∧
    ∀ (i : ι) (a : ℂ) {M : Type} [AddCommGroup M] [Module ℂ M]
      [LieRingModule L M] [LieModule ℂ L M],
      (∀ P : LieSubmodule ℂ L M, P = ⊥ ∨ P = ⊤) →
      ∀ v : M, v ≠ 0 → (∀ j, ⁅b.e j, v⁆ = 0) →
      let l : ι → ℂ := fun j => if i = j then a else 0
      v ∈ space b.h l →
      ∀ m : ι → ℂ, FiniteDimensional ℂ (space (M := M) b.h m) ∧
        Module.finrank ℂ (space (M := M) b.h m) =
          coeff b.A l m (level c l m) := by sorry

end OMA.S_mo_475085
