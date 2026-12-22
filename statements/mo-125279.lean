import Mathlib

/-!
# MathOverflow 125279: Sequences of non-crossing matchings by mutation

Source: https://mathoverflow.net/questions/125279
Credit: @agi2029

John Mangual, 22 March 2013, asks for the maps between necklaces,
maximal chains of 2-divisible noncrossing partitions, and parking functions.
David Savitt gives the maps in his answer. The first is Savitt, Theorem 6.10(1).
The second is the k = 2 case of Stanley, Theorems 3.1 and 5.1.

Conventions:
- The parameter n gives n + 1 pairs and a necklace or chain of length n + 1.
- The circle has points 0 through 2 * (n + 1) - 1 in cyclic order.
  The terminal matching shifts the first matching by minus one.
- Each chain step merges two blocks. For the parking label, add one to the
  chosen zero-based point to obtain the positive label used by Stanley.
- Both maps were checked by enumeration for one through five pairs.
-/

namespace OMA.S_mo_125279

abbrev Point (n : ℕ) := Fin (2 * (n + 1))

/-- The different equivalence classes of a partition, as finite sets. -/
noncomputable def blocks {n : ℕ} (p : Setoid (Point n)) : Finset (Finset (Point n)) := by
  classical
  exact Finset.univ.image fun x => Finset.univ.filter fun y => p.r x y

/-- Two distinct blocks cannot alternate around the circle. -/
def Noncrossing {n : ℕ} (p : Setoid (Point n)) : Prop :=
  ∀ a b c d : Point n, a < b → b < c → c < d → p.r a c → p.r b d → p.r a b

def IsMatching {n : ℕ} (p : Setoid (Point n)) : Prop :=
  Noncrossing p ∧ ∀ b ∈ blocks p, b.card = 2

/-- A flip replaces two paired blocks by two new blocks. -/
def IsFlip {n : ℕ} (p q : Setoid (Point n)) : Prop :=
  (blocks p \ blocks q).card = 2 ∧ (blocks q \ blocks p).card = 2

/-- Rotation by minus one. Pulling back along plus one shifts each block back. -/
def rotateBack {n : ℕ} (p : Setoid (Point n)) : Setoid (Point n) :=
  p.comap fun i => i + 1

/-- The matchings of a necklace, including both endpoints. -/
def Necklace (n : ℕ) :=
  { m : Fin (n + 1) → Setoid (Point n) //
    (∀ i, IsMatching (m i)) ∧
    (∀ i : Fin n, IsFlip (m i.castSucc) (m i.succ)) ∧
    m (Fin.last n) = rotateBack (m 0) }

/-- A maximal chain, in order from the finest partition to the one block partition. -/
def EvenChain (n : ℕ) :=
  { p : Fin (n + 1) → Setoid (Point n) //
    (∀ i, Noncrossing (p i) ∧ (∀ b ∈ blocks (p i), Even b.card) ∧
      (blocks (p i)).card = n + 1 - i.val) ∧
    (∀ i : Fin n, p i.castSucc ≤ p i.succ) }

/-- The sorted labels satisfy the 2-parking bounds, expressed by counts. -/
def TwoParking (n : ℕ) :=
  { a : Fin n → ℕ //
    (∀ i, 0 < a i) ∧
    (∀ j : Fin n, j.val + 1 ≤ (Finset.univ.filter fun i => a i ≤ 2 * (j.val + 1)).card) }

/-- The merge label is one more than the last point of the earlier block
before the first point of the later block. -/
def HasMergeLabel {n : ℕ} (p q : Setoid (Point n)) (k : ℕ) : Prop :=
  ∃ (b c : Finset (Point n)) (x y : Point n),
    b ∈ blocks p ∧ c ∈ blocks p ∧ b ≠ c ∧
    b ∪ c ∈ blocks q ∧
    IsLeast (↑c : Set (Point n)) y ∧
    IsGreatest {z : Point n | z ∈ b ∧ z < y} x ∧ k = x.val + 1

/-- The join map to maximal chains and the merge-label map to 2-parking functions. -/
theorem main : ∀ n : ℕ,
    (∃ e : Necklace n ≃ EvenChain n,
      ∀ m : Necklace n, ∀ i : Fin (n + 1), (e m).val i = (m.val 0 ⊔ m.val i)) ∧
    (∃ e : EvenChain n ≃ TwoParking n,
      ∀ p : EvenChain n, ∀ i : Fin n,
        HasMergeLabel (p.val i.castSucc) (p.val i.succ) ((e p).val i)) := by
  sorry

end OMA.S_mo_125279

