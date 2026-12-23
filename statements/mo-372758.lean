import Mathlib.Algebra.Group.Conj
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Do ordinary character tables determine Brauer character tables?
Source: https://mathoverflow.net/questions/372758/non-isomorphic-groups-with-same-character-tables-and-different-brauer-character

Brauer tables are the splitting-field tables: use algebraic closures for
eigenvalues and lift the prime-to-p roots of unity with one common choice
for the two groups. Equality means independent row and column permutations.
-/
namespace OMA.S_mo_372758

abbrev Representation (F G : Type*) [Field F] [Group G] (d : ℕ) :=
  G →* (Matrix (Fin d) (Fin d) F)ˣ

def IsIrreducible {F G : Type*} [Field F] [Group G] {d : ℕ}
    (ρ : Representation F G d) : Prop :=
  0 < d ∧ ∀ W : Submodule F (Fin d → F),
    (∀ (g : G) (x : Fin d → F), x ∈ W → (ρ g).val.mulVec x ∈ W) →
    W = ⊥ ∨ W = ⊤

noncomputable def representative {G : Type*} [Group G] (c : ConjClasses G) : G :=
  Classical.choose (ConjClasses.exists_rep c)

def ordinaryRows (F G : Type*) [Field F] [Group G] :
    Set (ConjClasses G → F) :=
  {χ | ∃ (d : ℕ) (ρ : Representation F G d), IsIrreducible ρ ∧
    ∀ c, χ c = Matrix.trace (ρ (representative c)).val}

def ordinaryBasis (F G : Type*) [Field F] [Group G] : Prop :=
  LinearIndependent F (fun χ : ordinaryRows F G => χ.val) ∧
  Submodule.span F (ordinaryRows F G) = ⊤

def RegularClass (p : ℕ) (G : Type*) [Group G] :=
  {c : ConjClasses G // Nat.Coprime (orderOf (representative c)) p}

def brauerRows {F E : Type*} [Field F] [Field E] (lift : F → E)
    (p : ℕ) (G : Type*) [Group G] : Set (RegularClass p G → E) :=
  {χ | ∃ (d : ℕ) (ρ : Representation F G d), IsIrreducible ρ ∧
    ∀ c, χ c = ((Matrix.charpoly (ρ (representative c.val)).val).roots.map lift).sum}

def sameTable {X Y F : Type*} (R : Set (X → F)) (S : Set (Y → F)) : Prop :=
  ∃ (row : R ≃ S) (col : X ≃ Y), ∀ r c, r.val c = (row r).val (col c)

def rootsCompatible {F E : Type*} [Field F] [Field E] (lift : F → E)
    (m : ℕ) : Prop :=
  lift 1 = 1 ∧
  ∀ α β : F, α ^ m = 1 → β ^ m = 1 →
    (lift α) ^ m = 1 ∧ lift (α * β) = lift α * lift β ∧
    (lift α = lift β → α = β)

theorem main :
    ∀ (A K G H : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
      [Field K] [CharZero K] [Algebra A K] [IsFractionRing A K]
      [Group G] [Group H] [Finite G] [Finite H]
      (p m : ℕ) [CharP (IsLocalRing.ResidueField A) p] [PerfectRing (IsLocalRing.ResidueField A) p]
      (_hp : p.Prime) (_hm : 0 < m) (_hcop : Nat.Coprime m p)
      (lift : AlgebraicClosure (IsLocalRing.ResidueField A) → AlgebraicClosure K)
      (_hlift : rootsCompatible lift m)
      (_hg : ∀ c : RegularClass p G, orderOf (representative c.val) ∣ m)
      (_hh : ∀ c : RegularClass p H, orderOf (representative c.val) ∣ m)
      (_hKG : ordinaryBasis K G) (_hKH : ordinaryBasis K H)
      (h : sameTable (ordinaryRows K G) (ordinaryRows K H)),
      sameTable (brauerRows lift p G) (brauerRows lift p H) := by
  sorry

end OMA.S_mo_372758
