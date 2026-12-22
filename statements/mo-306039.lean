import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow 306039: Is this partition problem strongly NP-complete?

Given $2N$ integers (`w : Fin (2 * N) → Int`) and forbidden pairs
`P : List (Fin (2 * N) × Fin (2 * N))`, a valid partition splits the $2N$ elements
into two sets of equal cardinality $N$ and equal sum with no forbidden pair on the
same side. Answer: **No** (assuming $\mathsf{P} \ne \mathsf{NP}$), via a bipartite
check plus 2D DP (`dpReach`) over connected components with pseudo-polynomial state
space $(2N+1)(2W+1) \le (2N+1)(4NM+1)$, where $W = \sum |w(v)|$, $M = \max |w(v)|$.
-/

namespace OMA.S_mo_306039

def Adj {n : Nat} (P : List (Fin n × Fin n)) (u v : Fin n) : Prop :=
  (u, v) ∈ P ∨ (v, u) ∈ P

inductive Path {n : Nat} (P : List (Fin n × Fin n)) : Fin n → Fin n → Prop where
  | refl (u : Fin n) : Path P u u
  | step {u v w : Fin n} : Adj P u v → Path P v w → Path P u w

def ProperColoring {n : Nat} (P : List (Fin n × Fin n)) (c : Fin n → Bool) : Prop :=
  ∀ e ∈ P, c e.1 ≠ c e.2

def IsBipartite {n : Nat} (P : List (Fin n × Fin n)) : Prop :=
  ∃ c : Fin n → Bool, ProperColoring P c

def countList {n : Nat} : List (Fin n) → (Fin n → Bool) → Nat
  | [], _ => 0
  | x :: xs, c => (if c x then 1 else 0) + countList xs c

def sumList {n : Nat} (w : Fin n → Int) : List (Fin n) → (Fin n → Bool) → Int
  | [], _ => 0
  | x :: xs, c => (if c x then w x else 0) + sumList w xs c

def signedSumList {n : Nat} (w : Fin n → Int) : List (Fin n) → (Fin n → Bool) → Int
  | [], _ => 0
  | x :: xs, c => (if c x then w x else -w x) + signedSumList w xs c

def absSumList {n : Nat} (w : Fin n → Int) : List (Fin n) → Nat
  | [] => 0
  | x :: xs => (w x).natAbs + absSumList w xs

def maxAbsList {n : Nat} (w : Fin n → Int) : List (Fin n) → Nat
  | [] => 0
  | x :: xs => max (w x).natAbs (maxAbsList w xs)

def totalAbsWeight {N : Nat} (w : Fin (2 * N) → Int) : Nat :=
  absSumList w (List.finRange (2 * N))

def maxAbsWeight {N : Nat} (w : Fin (2 * N) → Int) : Nat :=
  maxAbsList w (List.finRange (2 * N))

def ValidPartition {N : Nat} (w : Fin (2 * N) → Int)
    (P : List (Fin (2 * N) × Fin (2 * N))) (A : Fin (2 * N) → Bool) : Prop :=
  countList (List.finRange (2 * N)) A = N ∧
  sumList w (List.finRange (2 * N)) A = sumList w (List.finRange (2 * N)) (fun v => !A v) ∧
  ProperColoring P A

structure CompDecomp {N : Nat} (P : List (Fin (2 * N) × Fin (2 * N))) where
  comps : List (List (Fin (2 * N)))
  perm : List.Perm comps.flatten (List.finRange (2 * N))
  disjoint : List.Pairwise (fun C₁ C₂ => ∀ v, v ∈ C₁ → v ∉ C₂) comps
  connected : ∀ C ∈ comps, ∀ u ∈ C, ∀ v ∈ C, Path P u v
  closed : ∀ C ∈ comps, ∀ u v, Adj P u v → u ∈ C → v ∈ C

structure CompSummary where
  cardL : Nat
  cardR : Nat
  diff : Int

def compSummary {N : Nat} (w : Fin (2 * N) → Int) (ref : Fin (2 * N) → Bool)
    (C : List (Fin (2 * N))) : CompSummary :=
  { cardL := countList C ref, cardR := countList C (fun v => !ref v), diff := signedSumList w C ref }

def compSummaries {N : Nat} (w : Fin (2 * N) → Int) (ref : Fin (2 * N) → Bool)
    (comps : List (List (Fin (2 * N)))) : List CompSummary :=
  comps.map (compSummary w ref)

def dpReach : List CompSummary → Nat → Int → Bool
  | [], k, s => decide (k = 0 ∧ s = 0)
  | c :: cs, k, s =>
    (decide (c.cardL ≤ k) && dpReach cs (k - c.cardL) (s - c.diff)) ||
    (decide (c.cardR ≤ k) && dpReach cs (k - c.cardR) (s + c.diff))

theorem main :
    (∀ (N : Nat) (w : Fin (2 * N) → Int) (P : List (Fin (2 * N) × Fin (2 * N))),
      ¬ IsBipartite P → ¬ ∃ A, ValidPartition w P A) ∧
    (∀ (N : Nat) (w : Fin (2 * N) → Int) (P : List (Fin (2 * N) × Fin (2 * N)))
      (D : CompDecomp P) (ref : Fin (2 * N) → Bool),
      ProperColoring P ref →
      (dpReach (compSummaries w ref D.comps) N 0 = true ↔ ∃ A, ValidPartition w P A) ∧
      (∀ (i : Nat) (k : Nat) (s : Int),
        dpReach (compSummaries w ref (D.comps.drop i)) k s = true →
        k ≤ 2 * N ∧ -(totalAbsWeight w : Int) ≤ s ∧ s ≤ (totalAbsWeight w : Int)) ∧
      (2 * N + 1) * (2 * totalAbsWeight w + 1) ≤ (2 * N + 1) * (4 * N * maxAbsWeight w + 1)) := by
  sorry

end OMA.S_mo_306039
