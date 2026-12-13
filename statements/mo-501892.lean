import Mathlib

/-!
https://mathoverflow.net/questions/501892

Manfredini's generator list for the subgroup preserving consecutive blocks
omits the full twists between neighboring blocks. The corrected list uses one
full twist between every pair of different blocks. The strands below are
numbered from zero. The monotone color map describes the consecutive blocks,
and the chosen endpoints are the last strand of the earlier block and the
first strand of the later one.

We use the Birman-Ko-Lee presentation of the ordinary braid group. The band
between adjacent strands is the usual Artin generator and the square of a
band is the standard pure generator. Diagonal symbols for the identity and
reversed endpoint names are redundant generators. The permutation map sends
each band to the transposition of its endpoints. The final assertion proves necessity for every pair of blocks by omitting
that block pair from the corrected list.
There was no posted answer on MathOverflow.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_501892

abbrev Names (n : ℕ) := Fin n × Fin n
def letter {n : ℕ} (i j : Fin n) : FreeGroup (Names n) := FreeGroup.of (i,j)

inductive Rel (n : ℕ) : FreeGroup (Names n) → Prop where
 | diag (i : Fin n) : Rel n (letter i i)
 | symm (i j : Fin n) : Rel n (letter i j * (letter j i)⁻¹)
 | triA {i j k : Fin n} (h : i < j) (h' : j < k) :
    Rel n ((letter j k * letter i j) * (letter i k * letter j k)⁻¹)
 | triB {i j k : Fin n} (h : i < j) (h' : j < k) :
    Rel n ((letter j k * letter i j) * (letter i j * letter i k)⁻¹)
 | disjoint {i j k l : Fin n} (h : i < j) (h' : j < k) (h'' : k < l) :
    Rel n ((letter i j * letter k l) * (letter k l * letter i j)⁻¹)
 | nested {i j k l : Fin n} (h : i < j) (h' : j < k) (h'' : k < l) :
    Rel n ((letter i l * letter j k) * (letter j k * letter i l)⁻¹)

def relators (n : ℕ) : Set (FreeGroup (Names n)) := Rel n
abbrev Braid (n : ℕ) := PresentedGroup (relators n)
def band {n : ℕ} (i j : Fin n) : Braid n := PresentedGroup.of (i,j)

def Last {n : ℕ} (c : Fin n → ℕ) (i : Fin n) := ∀ a, c a = c i → a ≤ i
def First {n : ℕ} (c : Fin n → ℕ) (i : Fin n) := ∀ a, c a = c i → i ≤ a
def generators {n : ℕ} (c : Fin n → ℕ) : Set (Braid n) :=
  {b | (∃ i j : Fin n, i.val+1 = j.val ∧ c i = c j ∧ b = band i j) ∨
    ∃ i j : Fin n, c i < c j ∧ Last c i ∧ First c j ∧ b = band i j ^ 2}

def omitPair {n : ℕ} (c : Fin n → ℕ) (a b : Fin n) : Set (Braid n) :=
  {g | (∃ i j : Fin n, i.val+1 = j.val ∧ c i = c j ∧ g = band i j) ∨
    ∃ i j : Fin n, c i < c j ∧ Last c i ∧ First c j ∧ (c i ≠ c a ∨ c j ≠ c b) ∧
      g = band i j ^ 2}

theorem main :
    (∀ n, ∃ p : Braid n →* Equiv.Perm (Fin n), (∀ i j, p (band i j) = Equiv.swap i j) ∧
      ∀ c : Fin n → ℕ, Monotone c → ∀ b : Braid n,
        (∀ i, c (p b i) = c i) ↔ b ∈ Subgroup.closure (generators c)) ∧
    (∀ n (c : Fin n → ℕ), Monotone c → ∀ a b : Fin n, c a < c b →
      band a b ^ 2 ∉ Subgroup.closure (omitPair c a b)) := by sorry

end OMA.S_mo_501892
