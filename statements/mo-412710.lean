import Mathlib

/-!
# Orbits of a representation over the field with two elements

Source: https://mathoverflow.net/questions/412710

The question asks how to calculate specific orbits and their representatives from the
coefficients of the images of the basis vectors. The author specifies a vector space
of the form `F^n` with `F = 𝔽₂` in comment 1058067.

For any group representation over `𝔽₂` with a basis indexed by `Fin n`, the distinct
matrices of the group elements form a finite table. Column `j` of each matrix is the
coordinate vector of the image of basis vector `j`. Given that table and the coordinates
of an input vector, multiply each matrix by those coordinates to obtain its orbit.
The lexicographically least resulting vector is in the orbit, and two inputs have
the same representative exactly when they are in the same orbit.

The calculation for a specific orbit takes the complete table as input. It does
not require enumerating the ambient vector space. No bound on the size of the table
or the number of orbits is asserted.
-/

namespace OMA.S_mo_412710

open scoped Matrix

abbrev Coordinates (n : ℕ) := Fin n → ZMod 2
abbrev ActionMatrix (n : ℕ) := Matrix (Fin n) (Fin n) (ZMod 2)

noncomputable def actionMatrix {G V : Type*} [Group G] [AddCommGroup V]
    [Module (ZMod 2) V] {n : ℕ} (b : Module.Basis (Fin n) (ZMod 2) V)
    (ρ : Representation (ZMod 2) G V) (g : G) : ActionMatrix n :=
  fun i j => b.repr (ρ g (b j)) i

/-- Include the input to make the calculation total, even for an empty table.
    For a complete table, the identity matrix already contributes the input. -/
def orbitFromTable {n : ℕ} (table : Finset (ActionMatrix n)) (x : Coordinates n) :
    Finset (Coordinates n) :=
  insert x (table.image fun A => A *ᵥ x)

def coordinateOrder (n : ℕ) : LinearOrder (Coordinates n) :=
  LinearOrder.lift' (fun x => List.ofFn fun i => (x i).val) (by
    intro x y h
    have hval := List.ofFn_injective h
    exact funext fun i => ZMod.val_injective 2 (congrFun hval i))

def representative {n : ℕ} (table : Finset (ActionMatrix n)) (x : Coordinates n) :
    Coordinates n :=
  letI := coordinateOrder n
  (orbitFromTable table x).min' (Finset.insert_nonempty _ _)

theorem main :
    ∀ {G V : Type*} [Group G] [AddCommGroup V] [Module (ZMod 2) V]
    {n : ℕ} (b : Module.Basis (Fin n) (ZMod 2) V) (ρ : Representation (ZMod 2) G V),
    (∃ table : Finset (ActionMatrix n), ∀ A, A ∈ table ↔ ∃ g, actionMatrix b ρ g = A) ∧
    ∀ table : Finset (ActionMatrix n),
      (∀ A, A ∈ table ↔ ∃ g, actionMatrix b ρ g = A) →
      (∀ x y, y ∈ orbitFromTable table (b.equivFun x) ↔ ∃ g, b.equivFun (ρ g x) = y) ∧
      (∀ x, ∃ g, b.equivFun (ρ g x) = representative table (b.equivFun x)) ∧
      (∀ x y, representative table (b.equivFun x) = representative table (b.equivFun y) ↔
        ∃ g, ρ g x = y) := by
  sorry

end OMA.S_mo_412710
