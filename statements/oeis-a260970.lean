import Mathlib

/-!
OEIS A260970: Number of hereditarily transitive normal play partisan games
born on or before day n.

Conjecture (known for n <= 3): the number of antichains in the lattice of
hereditarily transitive normal play partisan games born on or before day n
is 2 ^ A000372(n) - 2, where A000372(n) is the n-th Dedekind number.

Reference: https://oeis.org/A260970
-/

namespace OMA.S_oeis_a260970

/-- A finite (short) normal play partisan game form, given by its finite lists
of Left options and Right options. -/
inductive GameForm : Type
  | mk (left right : List GameForm) : GameForm

/-- The Left options of a game form. -/
def GameForm.leftOptions : GameForm → List GameForm
  | .mk L _ => L

/-- The Right options of a game form. -/
def GameForm.rightOptions : GameForm → List GameForm
  | .mk _ R => R

/-- A game form is born on or before day n. -/
def GameForm.bornBy : ℕ → GameForm → Prop
  | 0, .mk L R => L = [] ∧ R = []
  | n + 1, .mk L R => (∀ x ∈ L, GameForm.bornBy n x) ∧ (∀ y ∈ R, GameForm.bornBy n y)

/-- Normal play comparison g <= h on game forms:
g <= h iff no Left option of g satisfies h <= g^L and no Right option of h satisfies h^R <= g. -/
def GameForm.le : GameForm → GameForm → Prop
  | .mk gL gR, .mk hL hR =>
    (∀ x ∈ gL, ¬ GameForm.le (.mk hL hR) x) ∧
    (∀ y ∈ hR, ¬ GameForm.le y (.mk gL gR))
termination_by g h => sizeOf g + sizeOf h
decreasing_by
  · have hx : sizeOf x < sizeOf gL := List.sizeOf_lt_of_mem ‹_›
    simp only [GameForm.mk.sizeOf_spec]
    omega
  · have hy : sizeOf y < sizeOf hR := List.sizeOf_lt_of_mem ‹_›
    simp only [GameForm.mk.sizeOf_spec]
    omega

/-- Normal play game equivalence: g = h iff g <= h and h <= g. -/
def GameForm.equiv (g h : GameForm) : Prop :=
  GameForm.le g h ∧ GameForm.le h g

/-- A game form is hereditarily transitive (option-closed) if every Left option of a Left option
is a Left option, every Right option of a Right option is a Right option, and recursively
every Left and Right option is hereditarily transitive. -/
def GameForm.IsHereditarilyTransitive : GameForm → Prop
  | .mk L R =>
    (∀ x ∈ L, ∀ z ∈ x.leftOptions, z ∈ L) ∧
    (∀ y ∈ R, ∀ z ∈ y.rightOptions, z ∈ R) ∧
    (∀ x ∈ L, GameForm.IsHereditarilyTransitive x) ∧
    (∀ y ∈ R, GameForm.IsHereditarilyTransitive y)
termination_by g => sizeOf g
decreasing_by
  · have hx : sizeOf x < sizeOf L := List.sizeOf_lt_of_mem ‹_›
    simp only [GameForm.mk.sizeOf_spec]
    omega
  · have hy : sizeOf y < sizeOf R := List.sizeOf_lt_of_mem ‹_›
    simp only [GameForm.mk.sizeOf_spec]
    omega

/-- The equivalence class (game value) of a game form under normal play equivalence. -/
def GameValue (g : GameForm) : Set GameForm :=
  {h : GameForm | GameForm.equiv g h}

/-- The induced partial order on game values. -/
def GameValue.le (u v : Set GameForm) : Prop :=
  ∃ g ∈ u, ∃ h ∈ v, GameForm.le g h

/-- The set of hereditarily transitive normal play partisan games (up to equivalence)
born on or before day n. -/
def HTGamesBornBy (n : ℕ) : Set (Set GameForm) :=
  {v | ∃ g : GameForm, GameForm.bornBy n g ∧ GameForm.IsHereditarilyTransitive g ∧ v = GameValue g}

/-- The n-th Dedekind number A000372(n), i.e. the number of antichains of subsets of Fin n. -/
noncomputable def dedekindNumber (n : ℕ) : ℕ :=
  Nat.card {A : Set (Finset (Fin n)) // IsAntichain (· ⊆ ·) A}

/-- Conjecture (OEIS A260970): For every n, the number of antichains in the lattice of
hereditarily transitive normal play partisan games born on or before day n equals
2 ^ A000372(n) - 2. -/
theorem main :
    ∀ n : ℕ,
      Nat.card {A : Set (Set GameForm) // A ⊆ HTGamesBornBy n ∧ IsAntichain GameValue.le A} =
        2 ^ dedekindNumber n - 2 := by
  sorry

end OMA.S_oeis_a260970
