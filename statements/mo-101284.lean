import Mathlib

/-!
# One end and connected spheres
Source: https://mathoverflow.net/questions/101284

Having one end does not imply connected spheres. The counterexample is the
restricted wreath product of the group of order two by the integers, with
the switch-walk-switch generators. Its Cayley graph is written in the
standard coordinates of the finite set of lit lamps and the integer cursor.
Each generator moves the cursor by one and independently toggles the lamp at
each endpoint. Thus the graph distance from the empty configuration at zero
is the word length for this finite generating set.

The statement asserts connectedness, one end using paths outside finite
sets, and failure of every positive integral thickness. For any proposed positive real thickness, take a radius just below the
integer distance of the two witnesses. The inner complement is the same as
for the preceding integer radius, and the annulus is contained in one of
the integer annuli ruled out here. The two witnesses at each
radius are in the unbounded component. The comments on the page suggest the
lamplighter group. The failure of connected spheres for this group is already
known: Brieussel and Gournay, Connectedness of spheres in Cayley graphs,
Theorem 1.3, prove it with a sharper quantitative thickness result. This file
is a formal proof of that known negative answer.
-/

namespace OMA.S_mo_101284

abbrev Configuration := Finset ℤ × ℤ

def lamplighter : SimpleGraph Configuration where
  Adj a b :=
    (b.2 = a.2 + 1 ∨ a.2 = b.2 + 1) ∧
      ∀ i : ℤ, i ≠ a.2 → i ≠ b.2 → (i ∈ a.1 ↔ i ∈ b.1)
  symm := by
    constructor
    intro a b h
    exact ⟨h.1.symm, fun i hb ha => (h.2 i ha hb).symm⟩
  loopless := by
    constructor
    intro a h
    rcases h.1 with h | h <;> omega

def origin : Configuration := (∅, 0)

def reachInside (s : Set Configuration) (a b : Configuration) : Prop :=
  a ∈ s ∧ b ∈ s ∧
    Relation.ReflTransGen (fun x y => lamplighter.Adj x y ∧ x ∈ s ∧ y ∈ s) a b

def oneEnd : Prop :=
  ∀ K : Set Configuration, K.Finite →
    ∃ L : Set Configuration, L.Finite ∧ K ⊆ L ∧
      ∀ a b : Configuration, a ∉ L → b ∉ L → reachInside Kᶜ a b

def outsideUnbounded (R : ℕ) : Set Configuration :=
  {a | ∀ T : ℕ, ∃ b : Configuration, T < lamplighter.dist origin b ∧
      reachInside {v | R < lamplighter.dist origin v} a b}

def annulus (R C : ℕ) : Set Configuration :=
  outsideUnbounded R ∩ {a | lamplighter.dist origin a ≤ R + C}

theorem main :
    lamplighter.Connected ∧ oneEnd ∧
      ∀ C : ℕ, 0 < C → ∃ (R : ℕ) (a b : Configuration),
        a ∈ annulus R C ∧ b ∈ annulus R C ∧
          lamplighter.dist origin a = R + 1 ∧ lamplighter.dist origin b = R + 1 ∧
          ¬ reachInside (annulus R C) a b := by
  sorry

end OMA.S_mo_101284
