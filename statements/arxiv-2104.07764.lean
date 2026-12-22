import Mathlib

/-!
# The parity-symmetric characterization of pr-graphs

Source: https://arxiv.org/abs/2104.07764
Authors: Hyobin Kim and Mark Siggers
Credit: @marcusbuffett

Conjecture 1.3 of version 4 is the characterization proved for reflexive
pr-graphs in Theorem 5.4. The three conditions below are (i), (ii*), and (iii).
As in Section 5, a pr-graph is represented after switching away pure blue
edges. The unicolored edges are red edges that are not purple. Invertible
pairs and chains use the walk definitions in the cited papers of Bok et al.
(arXiv:2005.05547v2 and arXiv:2206.01068).
-/

namespace OMA.S_arxiv_2104_07764

/-- A signed graph in the purple-red normal form. Red includes purple edges. -/
structure PrGraph (n : ℕ) where
  red : Fin n → Fin n → Prop
  purple : Fin n → Fin n → Prop
  redSymm : ∀ x y, red x y → red y x
  purpleSymm : ∀ x y, purple x y → purple y x
  purpleRed : ∀ ⦃x y⦄, purple x y → red x y

abbrev BipartiteVertex (n : ℕ) := Bool × Fin n
abbrev SwitchVertex (n : ℕ) := Fin n × Bool

def PrGraph.bipEdge {n : ℕ} (H : PrGraph n) (u v : BipartiteVertex n) : Prop :=
  u.1 ≠ v.1 ∧ H.red u.2 v.2

def PrGraph.bipPurple {n : ℕ} (H : PrGraph n) (u v : BipartiteVertex n) : Prop :=
  u.1 ≠ v.1 ∧ H.purple u.2 v.2

def PrGraph.avoids {n : ℕ} (H : PrGraph n)
    (u v : BipartiteVertex n × BipartiteVertex n) : Prop :=
  H.bipEdge u.1 v.1 ∧ H.bipEdge u.2 v.2 ∧ ¬ H.bipEdge u.1 v.2

def PrGraph.InvertiblePair {n : ℕ} (H : PrGraph n) : Prop :=
  ∃ u v : BipartiteVertex n, u ≠ v ∧ u.1 = v.1 ∧
    Relation.ReflTransGen H.avoids (u, v) (v, u) ∧
    Relation.ReflTransGen H.avoids (v, u) (u, v)

def PrGraph.Chain {n : ℕ} (H : PrGraph n) : Prop :=
  let single := fun u v => H.bipEdge u v ∧ ¬ H.bipPurple u v
  ∃ (m : ℕ) (u d : ℕ → BipartiteVertex n), 1 ≤ m ∧
    u 0 = d 0 ∧ u m = d m ∧
    single (u 0) (u 1) ∧ single (d (m - 1)) (d m) ∧
    H.bipPurple (d 0) (d 1) ∧ H.bipPurple (u (m - 1)) (u m) ∧
    ∀ i, 1 ≤ i → i + 1 < m →
      (H.bipEdge (u i) (u (i + 1)) ∧ H.bipEdge (d i) (d (i + 1)) ∧
        ¬ H.bipEdge (d i) (u (i + 1))) ∨
      (H.bipPurple (u i) (u (i + 1)) ∧ H.bipPurple (d i) (d (i + 1)) ∧
        ¬ H.bipPurple (d i) (u (i + 1)))

/-- The two rank orders in the bipartite resolution agree under parity flip. -/
def PrGraph.ParitySpecialMin {n : ℕ} (H : PrGraph n) : Prop :=
  ∃ rank : Bool → Equiv.Perm (Fin n),
    rank false = rank true ∧
    (∀ a b c d : Fin n, rank false a ≤ rank false b → rank true c ≤ rank true d →
      H.red a d → H.red b c → H.red a c) ∧
    ∀ p a b c, H.purple a b → H.red a c → ¬ H.purple a c →
      rank p b < rank p c

def PrGraph.switchRed {n : ℕ} (H : PrGraph n) (u v : SwitchVertex n) : Prop :=
  if u.2 = v.2 then H.red u.1 v.1 else H.purple u.1 v.1

def PrGraph.switchBlue {n : ℕ} (H : PrGraph n) (u v : SwitchVertex n) : Prop :=
  if u.2 = v.2 then H.purple u.1 v.1 else H.red u.1 v.1

/-- Semi-conservativity is preservation of all lists closed under the switch map. -/
def PrGraph.HasSemiConservativeWNU {n : ℕ} (H : PrGraph n) : Prop :=
  ∃ (k : ℕ) (φ : (Fin k → SwitchVertex n) → SwitchVertex n), 3 ≤ k ∧
    (∀ s t, (∀ i, H.switchRed (s i) (t i)) → H.switchRed (φ s) (φ t)) ∧
    (∀ s t, (∀ i, H.switchBlue (s i) (t i)) → H.switchBlue (φ s) (φ t)) ∧
    (∀ s, ∃ i, (φ s).1 = (s i).1) ∧
    (∀ x, φ (fun _ => x) = x) ∧
    ∀ (x y : SwitchVertex n) (i j : Fin k),
      φ (Function.update (fun _ => x) i y) =
        φ (Function.update (fun _ => x) j y)

theorem main :
    ∀ (n : ℕ) (H : PrGraph n),
      ((¬ H.InvertiblePair ∧ ¬ H.Chain) ↔ H.ParitySpecialMin) ∧
      (H.ParitySpecialMin ↔ H.HasSemiConservativeWNU) := by
  sorry

end OMA.S_arxiv_2104_07764
