import Mathlib

namespace OMA.S_mo_281636

inductive Tree (n : ℕ) where
  | leaf (unknot : Bool)
  | query (crossing : Fin n) (low high : Tree n)
  deriving DecidableEq

def Tree.run {n : ℕ} (a : Fin n → Bool) : Tree n → Bool
  | .leaf b => b
  | .query q l r => if a q then r.run a else l.run a

def Tree.cost {n : ℕ} (a : Fin n → Bool) : Tree n → ℕ
  | .leaf _ => 0
  | .query q l r => (if a q then r.cost a else l.cost a) + 1

def Tree.depth {n : ℕ} : Tree n → ℕ
  | .leaf _ => 0
  | .query _ l r => max l.depth r.depth + 1

def catalogue (n : ℕ) : ℕ → Finset (Tree n)
  | 0 => Finset.univ.image Tree.leaf
  | h+1 => Finset.univ.image Tree.leaf ∪
      (Finset.univ ×ˢ (catalogue n h ×ˢ catalogue n h)).image
        (fun p => Tree.query p.1 p.2.1 p.2.2)

def totalCost {m n : ℕ} (rows : Finset (Fin m)) (a : Fin m → Fin n → Bool)
    (t : Tree n) : ℕ :=
  ∑ w ∈ rows, t.cost (a w)

def correct {m n : ℕ} (rows : Finset (Fin m)) (a : Fin m → Fin n → Bool)
    (u : (Fin n → Bool) → Bool) (t : Tree n) : Prop :=
  ∀ w ∈ rows, t.run (a w) = u (a w)

def feasibleTrees {m n : ℕ} (rows : Finset (Fin m)) (a : Fin m → Fin n → Bool)
    (u : (Fin n → Bool) → Bool) : Finset (Tree n) :=
  (catalogue n rows.card).filter fun t => ∀ w ∈ rows, t.run (a w) = u (a w)

def optimalTrees {m n : ℕ} (rows : Finset (Fin m)) (a : Fin m → Fin n → Bool)
    (u : (Fin n → Bool) → Bool) : Finset (Tree n) :=
  let feasible := feasibleTrees rows a u
  feasible.filter fun t => ∀ v ∈ feasible, totalCost rows a t ≤ totalCost rows a v

def meanCost {m n : ℕ} (representative : Fin m → Fin n → Bool) (t : Tree n) : ℚ :=
  (totalCost Finset.univ representative t : ℚ) / (m : ℚ)

/--
For a fixed knot projection, a crossing assignment is a vector of `n` bits.
`knotType` labels its isotopy class among the `m` types realized by the projection.
The author specifies a uniform prior over one example of each type. A right inverse
of `knotType` encodes the chosen examples, and `unknot` is the label of the trivial knot.

This answers the minimum-average-query question in MathOverflow 281636.
The class labels and representatives are fixed before querying the unknown example.
Enumerating `optimalTrees` computes the exact optimal mean for those representatives.
-/
theorem main : ∀ (m n : ℕ) (knotType : (Fin n → Bool) → Fin m)
    (representative : Fin m → Fin n → Bool) (unknot : Fin m),
    Function.RightInverse representative knotType →
    let winners := optimalTrees Finset.univ representative (fun bits => decide (knotType bits = unknot))
    winners.Nonempty ∧ ∀ best ∈ winners,
      (∀ k, best.run (representative k) = decide (k = unknot)) ∧
      meanCost representative best ≤ (n : ℚ) ∧
      ∀ t : Tree n, (∀ k, t.run (representative k) = decide (k = unknot)) →
        meanCost representative best ≤ meanCost representative t := by
  sorry

end OMA.S_mo_281636
