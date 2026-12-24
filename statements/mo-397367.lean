import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Basic

/-!
Source: https://mathoverflow.net/questions/397367
Credit: @Kay0k1

Concrete rank five test input for the 6j calculation: the neutral SU(3)
level four fusion table in the order (00,11,30,03,22). The theorem checks
the based ring identities including associativity and Frobenius reciprocity,
the unique multiplicity two, and the exact raw scalar entry count. Each
triple and output contributes a square matrix of size the number of fusion
paths with multiplicities. With unit inputs omitted there are 1218 entries;
the largest block is eight by eight. This counts before gauge reduction
or pentagon constraints. Identification with the known modular category
is background, not a construction of modular data or proof of minimality.
-/

namespace OMA.S_mo_397367

abbrev I := Fin 5

def row (a b c d e : ℕ) (i : I) : ℕ :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => e

def N (i j : I) : I → ℕ :=
  match i.val, j.val with
  | 0, _ => fun k => if k = j then 1 else 0
  | _, 0 => fun k => if k = i then 1 else 0
  | 1, 1 => row 1 2 1 1 1
  | 1, 2 | 2, 1 => row 0 1 1 0 1
  | 1, 3 | 3, 1 => row 0 1 0 1 1
  | 1, 4 | 4, 1 => row 0 1 1 1 1
  | 2, 2 => row 0 0 0 1 1
  | 3, 3 => row 0 0 1 0 1
  | 2, 3 | 3, 2 => row 1 1 0 0 0
  | 2, 4 | 4, 2 => row 0 1 0 1 0
  | 3, 4 | 4, 3 => row 0 1 1 0 0
  | _, _ => row 1 1 0 0 1

def dual (i : I) : I := if i = 2 then 3 else if i = 3 then 2 else i

def nonunit (f : I → ℕ) := f 1 + f 2 + f 3 + f 4
def total (f : I → ℕ) := f 0 + nonunit f
def paths (i j k l : I) := total fun t => N i j t * N t k l

def entries := nonunit fun i => nonunit fun j => nonunit fun k =>
  total fun l => paths i j k l ^ 2

theorem main :
    (∀ i j : I, N 0 i j = (if i = j then 1 else 0) ∧ dual (dual i) = i) ∧
    (∀ i j k : I, N i j k = N j i k ∧ N i j k = N (dual i) k j ∧
      (if i = 1 ∧ j = 1 ∧ k = 1 then N i j k = 2 else N i j k ≤ 1)) ∧
    (∀ i j k l : I, paths i j k l = paths j k i l ∧ paths i j k l ≤ 8) ∧
    paths 1 1 1 1 = 8 ∧ entries = 1218 := by
  sorry

end OMA.S_mo_397367
