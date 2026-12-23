import Mathlib

/-!
# The same-parity short roots in A'Campo's chain representation

Source: https://mathoverflow.net/questions/403315

The indexed coordinates start at zero; the vanishing cycles retain their
one-based indices. The odd chain is represented on the symplectic quotient.
-/

open scoped BigOperators

namespace OMA.S_mo_403315

abbrev Lattice (R : Type) (g : ℕ) := Fin g → R × R

variable {R : Type} [CommRing R] {g : ℕ}

def pairing (x y : Lattice R g) : R :=
  ∑ k, ((x k).1 * (y k).2 - (x k).2 * (y k).1)

def first (i : ℕ) : Lattice R g := fun k => (if k.val = i then 1 else 0, 0)

def second (i : ℕ) : Lattice R g := fun k => (0, if k.val = i then 1 else 0)

/-- The formula is also valid for the last cycle of the odd chain: the
out-of-range first basis vector is zero, as required in the quotient. -/
def cycle (k : ℕ) : Lattice R g :=
  if k % 2 = 0 then second (k / 2 - 1)
  else first (k / 2) - if k / 2 = 0 then 0 else first (k / 2 - 1)

def twistAction (v : Lattice R g) (t : R) (x : Lattice R g) : Lattice R g :=
  x - (t * pairing x v) • v

def monodromy (R : Type) [CommRing R] (g : ℕ) (oddChain : Bool) :
    Subgroup (Equiv.Perm (Lattice R g)) :=
  Subgroup.closure {w | ∃ k : ℕ, 0 < k ∧ k ≤ 2 * g + (if oddChain then 1 else 0) ∧
    ∀ x, w x = twistAction (cycle k) 1 x}

/-- The swapped symplectic pairs are those with even one-based index. -/
def paperP (i : ℕ) : Lattice R g := if (i + 1) % 2 = 0 then second i else first i

def paperQ (i : ℕ) : Lattice R g := if (i + 1) % 2 = 0 then -first i else second i

def shortRoot (i j : ℕ) (t : R) (x : Lattice R g) : Lattice R g :=
  let u : Lattice R g := if (i + 1) % 2 = 0 then paperP i else paperQ i
  let v : Lattice R g := if (i + 1) % 2 = 0 then paperP j else paperQ j
  x - (t * pairing x v) • u - (t * pairing x u) • v

/-- The parameter-two root element has a word in the standard twists over
any ring. Over the integers its powers generate the doubled root subgroup.
The claimed inclusion of the full doubled root subgroup over arbitrary rings
fails already over the rationals, with parameter twice one quarter. -/
theorem main :
    (∀ (R : Type) [CommRing R] (g : ℕ) (oddChain : Bool) (i j : ℕ),
      i < j → j < g → i % 2 = j % 2 →
      ∃ w ∈ monodromy R g oddChain, ∀ (m : ℤ) (x : Lattice R g),
        (w ^ m) x = shortRoot i j (2 * (m : R)) x) ∧
    (∀ w ∈ monodromy ℚ 3 false, ∃ x : Lattice ℚ 3,
      w x ≠ shortRoot 0 2 (2 * (1 / 4)) x) := by
  sorry

end OMA.S_mo_403315
