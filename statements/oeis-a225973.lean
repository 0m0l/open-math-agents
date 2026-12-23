import Mathlib

/-! # OEIS A225973, union-closed families of positive integer labels by weight

Each block is nonempty. The empty family has weight zero. The same label
contributes its value once for every block that contains it. Family identity
retains both the labels and every member block, as in the examples at
https://oeis.org/A225973 .

The counting problem asks for the number of such families of weight n. Its
finite answer below is a subset-sum recursion: consider each affordable
block in turn and either skip it or subtract its weight, then retain the
union-closed outputs. The first equality also gives the elementary bounded
ground-set enumeration.
-/

namespace OMA.S_oeis_a225973

abbrev Block := Finset ℕ
abbrev Family := Finset Block

def Closed (F : Family) : Prop := ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F

instance (F : Family) : Decidable (Closed F) :=
  inferInstanceAs (Decidable (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F))

def blockWeight (A : Block) : ℕ := ∑ i ∈ A, i

def weight (F : Family) : ℕ := ∑ A ∈ F, blockWeight A

def realizes (n : ℕ) (F : Family) : Prop :=
  ∅ ∉ F ∧ (∀ A ∈ F, ∀ i ∈ A, 0 < i) ∧ Closed F ∧ weight F = n

def candidates (n : ℕ) : Family := (Finset.Icc 1 n).powerset.erase ∅

def enumerate (n : ℕ) : Finset Family :=
  (candidates n).powerset.filter (fun F => Closed F ∧ weight F = n)

def rawBlocks : ℕ → List Block
  | 0 => [∅]
  | n+1 => rawBlocks n ++ (rawBlocks n).map (insert (n+1))

def affordable (n : ℕ) : List Block :=
  (rawBlocks n).filter (fun A => decide (A ≠ ∅ ∧ blockWeight A ≤ n))

def pack : List Block → ℕ → Finset Family
  | [], n => if n = 0 then {∅} else ∅
  | A::xs, n =>
      pack xs n ∪
        if blockWeight A ≤ n then
          ((pack xs (n - blockWeight A)).filter (fun H => A ∉ H)).image (insert A)
        else ∅

def counted (n : ℕ) : Finset Family :=
  (pack (affordable n) n).filter Closed

theorem main : ∀ n : ℕ,
    {F | realizes n F} = (enumerate n : Set Family) ∧
    Set.ncard {F | realizes n F} = (counted n).card := by sorry

end OMA.S_oeis_a225973
