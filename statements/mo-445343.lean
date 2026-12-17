import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.Topology.Compactness.Compact
import Mathlib.Order.Interval.Finset.Nat

/-!
# The full fan theorem in a Grothendieck topos with enough points

Source: https://mathoverflow.net/questions/445343

We use the Kripke–Joyal interpretation on a site. At a stage `X`, a
predicate of finite binary words gives a truth sieve for each constant
word. A generalized binary sequence gives, at each index, a
complementary pair of closed truth sieves for its two bit values.
The statement allows arbitrary truth sieves for the word predicate,
including the closed truth sieves of every internal predicate.

A family of basic cylinders that is a bar has a local finite subcover.
In particular, an arbitrary internal open cover gives such a bar by
taking the truth value that the cylinder of a word lies in some member
of the cover. Cylinders form the basis, and for finitely many cylinders
the witnessing cover members can be chosen over a common local cover.
-/

universe u v

namespace OMA.S_mo_445343

open CategoryTheory

/-- The external indices of the basic cylinders of the internal Cantor space. -/
abbrev Word := Σ n : ℕ, Fin n → Bool

def pathPrefix (a : ℕ → Bool) (n : ℕ) : Word :=
  ⟨n, fun i => a i.val⟩

def shortPrefix {N : ℕ} (a : Fin N → Bool) (n : Fin (N + 1)) : Word :=
  ⟨n.val, fun i => a ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ n.isLt)⟩⟩

variable {C : Type u} [Category.{v} C] {X : C}

/-- Local truth values of the two possible values of each bit. -/
structure Path (J : GrothendieckTopology C) (X : C) where
  bit : ℕ → Bool → Sieve X
  closed (i : ℕ) (b : Bool) ⦃Y : C⦄ (f : Y ⟶ X) :
    J.Covers (bit i b) f → bit i b f
  total (i : ℕ) : bit i false ⊔ bit i true ∈ J X
  disjoint (i : ℕ) ⦃Y : C⦄ (f : Y ⟶ X) :
    bit i false f → bit i true f → (⊥ : Sieve Y) ∈ J Y

/-- The truth sieve that a path has a prefix in the given predicate. -/
def hits (B : Word → Sieve X) {J : GrothendieckTopology C} (a : Path J X) : Sieve X where
  arrows _ f := ∃ s : Word, B s f ∧ ∀ i : Fin s.1, a.bit i.val (s.2 i) f
  downward_closed := by
    rintro Y Z f ⟨s, hs, ha⟩ g
    exact ⟨s, (B s).downward_closed hs g, fun i => (a.bit _ _).downward_closed (ha i) g⟩

/-- The full bar condition, evaluated at all further stages and all their paths. -/
def IsBar (J : GrothendieckTopology C) (B : Word → Sieve X) : Prop :=
  ∀ ⦃Y : C⦄ (f : Y ⟶ X) (a : Path J Y), hits (fun s => (B s).pullback f) a ∈ J Y

/-- A local witness specifies a depth at which every word has a prefix in the bar.
There are finitely many words of at most this depth, and their cylinders cover
Cantor space. This finite cover criterion also holds internally. -/
def finiteSubcover (B : Word → Sieve X) : Sieve X where
  arrows _ f := ∃ N : ℕ, ∀ a : Fin N → Bool, ∃ n : Fin (N + 1), B (shortPrefix a n) f
  downward_closed := by
    rintro Y Z f ⟨N, hN⟩ g
    refine ⟨N, fun a => ?_⟩
    obtain ⟨n, hn⟩ := hN a
    exact ⟨n, (B (shortPrefix a n)).downward_closed hn g⟩

theorem main : ∀ (J : GrothendieckTopology C)
    [GrothendieckTopology.HasEnoughPoints.{max u v} J]
    (B : Word → Sieve X), IsBar J B → finiteSubcover B ∈ J X := by
  sorry

end OMA.S_mo_445343
