import Mathlib.Order.Lattice.Congruence
import Mathlib.Data.Finite.Defs

/-!
# A property strictly between congruence uniformity and semidistributivity

Source: https://mathoverflow.net/questions/415486 (Martin Rubey)
Credit: @samuelkahessay

We answer the concrete request for an intermediate finite lattice property.
By Reading, Speyer and Thomas, *The fundamental theorem of finite
semidistributive lattices*, §7.2, congruence uniformity is equivalent to
semidistributivity plus antisymmetry of the forcing preorder on join
irreducibles. Two edges generate the same congruence precisely when every
congruence contracts both or neither.

Restrict this injectivity test to join irreducibles above the socle
(the join of all atoms). We assert both implications and strictness of both.
-/

namespace OMA.S_mo_415486

variable (L : Type) [Lattice L]

def Semidistributive : Prop :=
  ∀ x y z : L, (x ⊔ y = x ⊔ z → x ⊔ (y ⊓ z) = x ⊔ y) ∧
    (x ⊓ y = x ⊓ z → x ⊓ (y ⊔ z) = x ⊓ y)

variable {L}

/-- The strict lower set of j has greatest member p. -/
def Lower (j p : L) : Prop :=
  p ⊔ j = j ∧ p ≠ j ∧ ∀ x, x ⊔ j = j → x ≠ j → x ⊔ p = p

def AboveSocle (j : L) : Prop :=
  ∀ a b : L, Lower a b → (∀ x, b ⊔ x = x) → a ⊔ j = j

def Separates (P : L → Prop) : Prop :=
  ∀ j p k q : L, Lower j p → Lower k q → P j → P k →
    (∀ c : LatticeCon L, c.r j p ↔ c.r k q) → j = k

variable (L)

def CongruenceUniform : Prop := Semidistributive L ∧ Separates (fun _ : L => True)

def Intermediate : Prop := Semidistributive L ∧ Separates (AboveSocle (L := L))

theorem main :
    (∀ (L : Type) [Lattice L] [Finite L], CongruenceUniform L → Intermediate L) ∧
    (∀ (L : Type) [Lattice L] [Finite L], Intermediate L → Semidistributive L) ∧
    (∃ (L : Type) (_ : Lattice L) (_ : Finite L), Intermediate L ∧ ¬ CongruenceUniform L) ∧
    (∃ (L : Type) (_ : Lattice L) (_ : Finite L), Semidistributive L ∧ ¬ Intermediate L) := by
  sorry

end OMA.S_mo_415486
