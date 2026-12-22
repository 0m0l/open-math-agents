import Mathlib

namespace OMA.S_oeis_a365440

abbrev Cell := ℕ × ℕ

/-- The A237591 half-path is the difference of neighboring A235791 entries. -/
def halfRuns (n : ℕ) : List ℕ :=
  let endpoints := (List.range ((Nat.sqrt (8*n+1) - 1) / 2)).map fun i =>
      1 + (n - (i+1)*(i+2)/2) / (i+1)
  endpoints.zipWith Nat.sub (endpoints.drop 1 ++ [0])

def heights : ℕ → List ℕ → List ℕ
  | h, a :: b :: tail => List.replicate a h ++ heights (h-b) tail
  | _, _ => []

def area (n : ℕ) : Finset Cell :=
  let r := halfRuns n
  let h := heights n (r ++ r.reverse)
  (Finset.range n ×ˢ Finset.range n).filter fun p => p.2 < h[p.1]?.getD 0

def layer (n : ℕ) : Finset Cell := area n \ area (n-1)

def adjacent (p q : Cell) : Bool :=
  decide (p.1 + q.1 - 2 * min p.1 q.1 + (p.2 + q.2 - 2 * min p.2 q.2) = 1)

def spread (s seen : Finset Cell) : Finset Cell :=
  seen ∪ s.filter (fun q => (seen.filter (fun p => adjacent p q)).Nonempty)

def connected (s : Finset Cell) : Prop :=
  s.Nonempty ∧ (s.filter fun p => (spread s)^[s.card] {p} = s) = s

def separated (s t : Finset Cell) : Prop :=
  ((s ×ˢ t).filter fun p => adjacent p.1 p.2) = ∅

/-- Width is measured along diagonals parallel to the main diagonal. -/
def diagonal (p : Cell) : ℤ := (p.1 : ℤ) - p.2

def widthOne (s : Finset Cell) : Prop := (s.image diagonal).card = s.card

def vertices (p : Cell) : Finset Cell :=
  {p, (p.1+1,p.2), (p.1,p.2+1), (p.1+1,p.2+1)}

def cornersAt (s : Finset Cell) (v : Cell) : ℕ :=
  let near := s.filter fun p => v ∈ vertices p
  if near.card = 1 ∨ near.card = 3 then 1
  else if near.card = 2 ∧ ((near ×ˢ near).filter fun p => adjacent p.1 p.2) = ∅ then 2 else 0

def sides (s : Finset Cell) : ℕ :=
  ∑ v ∈ s.biUnion vertices, cornersAt s v

def twoParts (n : ℕ) (s t : Finset Cell) : Prop :=
  s ∪ t = layer n ∧ Disjoint s t ∧ connected s ∧ connected t ∧
    separated s t ∧ widthOne s ∧ widthOne t

def inColumn (n k : ℕ) : Prop :=
  ∃ s t : Finset Cell, twoParts n s t ∧ sides s = 2^(k+1) ∧ sides t = 2^(k+1)

def difference (n i : ℕ) : ℤ :=
  ((halfRuns n)[i]?.getD 0 : ℤ) - (halfRuns (n-1))[i]?.getD 0

def expected (k : ℕ) : List ℤ :=
  [1] ++ List.replicate (2^(k+1)-3) 0 ++ [-1,1]

theorem main :
    (∀ k n : ℕ, 0 < k → 0 < n →
      (inColumn n k ↔ ∀ i : ℕ, difference n i = (expected k)[i]?.getD 0)) ∧
    (∀ k n : ℕ, 0 < k → inColumn n k → ∃ s t : Finset Cell, twoParts n s t) ∧
    {n : ℕ | ∃ k : ℕ, 0 < k ∧ inColumn n k}.Infinite := by
  sorry

end OMA.S_oeis_a365440
