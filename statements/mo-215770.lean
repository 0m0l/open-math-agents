import Mathlib

/-!
# Recognizing representation rings of finite groups

Source: https://mathoverflow.net/questions/215770
Credit: @sturdy4days

The question asks for a characterization of the underlying rings. We give an
effective criterion on integral multiplication tables. If the additive rank
is `r`, Landau's class-equation bound reduces the search to group orders
at most `r ^ (2 ^ (r - 1))`. The points of the ring and the conjugacy
classes of a candidate index the rows of two evaluation matrices. Matching
their integral column spans up to a row permutation recognizes the ring.

The character realizations follow the definitions in MO 61342 (@Andyi955)
and MO 328391 (@saphitv).
-/

namespace OMA.S_mo_215770

/-- The integral ring of virtual characters under pointwise multiplication. -/
noncomputable def virtualCharacterRing (G : Type) [Group G] : Subring (G → ℂ) :=
  Subring.closure (Set.range fun V : FDRep ℂ G => V.character)

/-- Ordinary irreducible characters, with isomorphic representations counted once. -/
def irreducibleCharacters (G : Type) [Group G] :=
  {χ : G → ℂ // ∃ V : FDRep ℂ G, CategoryTheory.Simple V ∧ V.character = χ}

/-- Realization by the complex representation ring of a finite group. -/
def realizable (R : Type*) [CommRing R] : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Fintype G), Nonempty (R ≃+* virtualCharacterRing G)

/-- The rank, the coordinates of the unit, and the integral structure constants
of multiplication, with the three basis indices in lexicographic order. -/
noncomputable def tableCode {r : ℕ} {R : Type*} [CommRing R]
    (b : Module.Basis (Fin r) ℤ R) : ℕ × List ℤ :=
  (r, List.ofFn (fun k => b.repr 1 k) ++
    ((List.ofFn fun i => List.ofFn fun j => List.ofFn fun k =>
      b.repr (b i * b j) k).flatten).flatten)

/-- Match the two integral evaluation lattices after permuting the geometric
points. For a finite free ring the complex values of every point are algebraic.
The character columns come from the genuine ordinary character table of `G`. -/
def characterTableMatch {r : ℕ} {R : Type*} [CommRing R] (b : Module.Basis (Fin r) ℤ R)
    (G : Type) [Group G] : Prop :=
  ∃ (points : Fin r ≃ (R →+* ℂ)) (representatives : Fin r → G)
    (characters : Fin r ≃ irreducibleCharacters G),
    Function.Bijective (fun i => ConjClasses.mk (representatives i)) ∧
    ∃ σ : Equiv.Perm (Fin r),
      Submodule.span ℤ (Set.range fun j : Fin r => fun i : Fin r => points (σ i) (b j)) =
      Submodule.span ℤ (Set.range fun j : Fin r => fun i : Fin r =>
        (characters j).val (representatives i))

/-- Run the character-table criterion on the finite range of candidate orders. -/
def boundedMatch {r : ℕ} {R : Type*} [CommRing R] (b : Module.Basis (Fin r) ℤ R) : Prop :=
  ∃ m : ℕ, 0 < m ∧ m ≤ r ^ (2 ^ (r - 1)) ∧
    ∃ _ : Group (Fin m), characterTableMatch b (Fin m)

/-- A commutative ring is a finite group representation ring exactly when it has
an integral basis passing the bounded character-table test. One computable
function decides this condition on the multiplication tables of finite free
commutative unital rings, including the rank-zero case. -/
theorem main :
    (∀ (R : Type*) [CommRing R], realizable R ↔
      ∃ (r : ℕ) (b : Module.Basis (Fin r) ℤ R), boundedMatch b) ∧
    ∃ recognize : ℕ × List ℤ → Bool, Computable recognize ∧
      ∀ (r : ℕ) (R : Type*) [CommRing R] (b : Module.Basis (Fin r) ℤ R),
        recognize (tableCode b) = true ↔ boundedMatch b := by
  sorry

end OMA.S_mo_215770
