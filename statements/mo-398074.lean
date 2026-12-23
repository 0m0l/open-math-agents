import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.Countable
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.List.OfFn
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.WellFounded
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Push
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.Linarith

/-!
# Laver generic reals and ground-model involutions
Source: https://mathoverflow.net/questions/398074/relation-between-laver-generic-reals
Credit: @Cameron-Lyons

For Laver generics x,y over a countable transitive model M,
M[x] = M[y] iff a single involution of the naturals in M takes
their ranges to each other modulo finite sets. Below any tree
of generics there is a subtree with the same stem on which
distinct branches generate distinct extensions. For generic subranges
of a common Laver real the criterion reduces to finite difference.

The Lean statement uses a fragment of genericity. A table P
assigns each increasing prefix (a finite set) an infinite set
of successors. A dense test can be met by thinning any table.
The two test families here ask, respectively, for widely spaced
values in the whole table, and convergence of a given reading
along each row. We prove density for every parameter. Passing
the tests asks for ground tables meeting them and followed by X
past finitely many terms. Every Laver generic passes, since a
table can be thinned at all nodes above the current stem.

Ground lists the operations of the transitive model used in
the argument. A code r reads Y from X if at each sufficiently
large point m of X it gives the bits of Y through m from the
prefix of X through m. For a Laver generic X this is equivalent
to Y ∈ M[X] by pure decision and fusion, as explained in the
proof file. The equivalence with an involution is proved for
all infinite sets passing the tests. Hence it applies to the
generics in the question. The tree conclusion preserves the
original stem even when branches do not start out increasing.

A tree below a fixed stem is represented by its infinite sets
of successors, indexed by finite sequences past that stem.
Values at unreachable nodes can be arbitrary infinite sets.
Shrinking the successor sets preserves the stem.
-/

namespace OMA.S_mo_398074

open Set Function
open scoped Classical

noncomputable section

abbrev RealSet := Set ℕ
abbrev Predictor := Finset ℕ → RealSet

def firstAfter (s : RealSet) (k : ℕ) :=
  if h : ∃ n ∈ s, k < n then Nat.find h else 0

def cost (r : Predictor) (k : ℕ) :=
  ((Finset.range (k+1)).powerset).sup fun s => firstAfter (r s) k

def close (g : ℕ → ℕ) (a b : ℕ) := a ≤ g b ∧ b ≤ g a

def pair (g : ℕ → ℕ) (S T : RealSet) (a b : ℕ) :=
  close g a b ∧ ((a ∈ S ∧ b ∈ T) ∨ (a ∈ T ∧ b ∈ S))

def exchange (g : ℕ → ℕ) (S T : RealSet) (a : ℕ) :=
  if h : ∃ b, pair g S T a b then Nat.find h else a

def splits (P : Predictor) := ∀ s, (P s).Infinite

def dense (D : Predictor → Prop) :=
  ∀ P, splits P → ∃ U, splits U ∧ (∀ s, U s ⊆ P s) ∧ D U

def pool (U : Predictor) : RealSet := {a | ∃ s, a ∈ U s}

def sparse (g : ℕ → ℕ) (S : RealSet) :=
  ∀ a ∈ S, ∀ b ∈ S, a < b → g (g a) < b

def spacing (g : ℕ → ℕ) (U : Predictor) := sparse g (pool U)

def rowLimit (r U : Predictor) : Predictor := fun s =>
  {i | ∃ k : ℕ, ∀ m ∈ U s, k < m → i ∈ r (insert m s)}

def settled (r U : Predictor) (s : Finset ℕ) (t k : ℕ) :=
  ∀ m ∈ U s, k < m → ∀ i ≤ t, (i ∈ r (insert m s) ↔ i ∈ rowLimit r U s)

def converges (r U : Predictor) := ∀ s t, ∃ k, settled r U s t k

def cutoff (r U : Predictor) (s : Finset ℕ) (t : ℕ) :=
  if h : ∃ k, settled r U s t k then Nat.find h else 0

def delay (r U : Predictor) (t : ℕ) :=
  max t (((Finset.range (t+1)).powerset).sup fun s => cutoff r U s t)

structure Ground where
  maps : Set (ℕ → ℕ)
  sets : Set RealSet
  rules : Set Predictor
  count : maps.Countable
  idMap : id ∈ maps
  bound : ∀ f ∈ maps, ∀ g ∈ maps, ∃ h ∈ maps, Monotone h ∧
    ∀ n, n ≤ h n ∧ f n ≤ h n ∧ g n ≤ h n
  unionRows : ∀ U ∈ rules, pool U ∈ sets
  limits : ∀ r ∈ rules, ∀ U ∈ rules, rowLimit r U ∈ rules
  delays : ∀ r ∈ rules, ∀ U ∈ rules, delay r U ∈ maps
  prices : ∀ r ∈ rules, cost r ∈ maps
  pre : ∀ f ∈ maps, (fun s : Finset ℕ => {n | f n ∈ s}) ∈ rules
  swap : ∀ f ∈ maps, ∀ S ∈ sets, ∀ T ∈ sets, exchange f S T ∈ maps

def clip (X : RealSet) (k : ℕ) := (Finset.range (k+1)).filter fun i => i ∈ X

def follows (X : RealSet) (U : Predictor) :=
  ∃ N : ℕ, ∀ u ∈ X, N ≤ u → ∀ m ∈ X, u < m →
    (∀ v ∈ X, u < v → m ≤ v) → m ∈ U (clip X u)

def meets (G : Ground) (X : RealSet) (D : Predictor → Prop) :=
  dense D → ∃ U ∈ G.rules, splits U ∧ D U ∧ follows X U

def passes (G : Ground) (X : RealSet) :=
  X.Infinite ∧ (∀ g ∈ G.maps, meets G X (spacing g)) ∧
    (∀ r ∈ G.rules, meets G X (converges r))

def coded (G : Ground) (X Y : RealSet) :=
  ∃ r ∈ G.rules, ∃ N : ℕ, ∀ m ∈ X, N ≤ m →
    ∀ i, N ≤ i → i ≤ m → (i ∈ Y ↔ i ∈ r (clip X m))

def sameExtension (G : Ground) (X Y : RealSet) := coded G X Y ∧ coded G Y X

def byInvolution (G : Ground) (X Y : RealSet) :=
  ∃ p ∈ G.maps, Involutive p ∧ ∃ N : ℕ, ∀ n ≥ N, (n ∈ Y ↔ p n ∈ X)

def tailEq (X Y : RealSet) := ∃ N : ℕ, ∀ n ≥ N, (n ∈ X ↔ n ∈ Y)

abbrev Tree := List ℕ → RealSet
def laver (T : Tree) := ∀ s, (T s).Infinite
def prefixAt (b : ℕ → ℕ) (n : ℕ) := List.ofFn fun i : Fin n => b i
def branch (T : Tree) (b : ℕ → ℕ) := ∀ n, b n ∈ T (prefixAt b n)

theorem main : ∀ G : Ground,
    ((∀ g, dense (spacing g)) ∧ (∀ r, dense (converges r))) ∧
    (∀ X Y, passes G X → passes G Y →
      (sameExtension G X Y ↔ byInvolution G X Y)) ∧
    (∀ Z, passes G Z → ∀ X Y, passes G X → passes G Y → X ⊆ Z → Y ⊆ Z →
      (sameExtension G X Y ↔ tailEq X Y)) ∧
    (∀ p : Tree, laver p → ∃ q : Tree, laver q ∧ (∀ s, q s ⊆ p s) ∧
       ∀ b c, branch q b → branch q c → b ≠ c →
         ¬ byInvolution G (range b) (range c)) := by
  sorry

end

end OMA.S_mo_398074
