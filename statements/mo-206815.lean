import Mathlib

/-!
# The Prime Shuffle Puzzle
Source: https://mathoverflow.net/questions/206815 (Marzio De Biasi, including the binary-input clarification)
Credit: @mk1over137-source

Both decision problems are NP-complete, even with pairwise distinct
entries within each tuple. The statement gives the arithmetic verification
and the uniform reductions that establish this classification, taking the
standard NP-completeness of Independent Set on cubic graphs as background
(Garey and Johnson, GT20). It does not assume either answer to P versus NP.

For an arbitrary guessed permutation, index the input tuples by a finite
set. In the verification bound, a is the permuted base, b the permuted
exponent (the product of the last two labels for triples), and W bounds
the bit length of each label. Exponents can be clipped at the bit length
of K, so the product can be compared to K with polynomially many bit
operations. A nonpositive threshold is always a no instance.

In the reduction, positions are vertices. Include both orientations of
each edge in a simple cubic graph. For triples append the new position
none to every oriented edge. All positions, including none, can be permuted.
One can scan polynomially bounded integers for two prime intervals, take
any n-k small primes and k large primes, then compute the indicated threshold.
Every such labeling works. The bounds apply independently of the graph.
The complexity interpretation uses standard binary integer algorithms.
-/

namespace OMA.S_mo_206815

open Finset

def pairProduct {V : Type} (edges : Finset (V × V)) (p : V → ℕ) : ℕ :=
  ∏ e ∈ edges, p e.1 ^ p e.2

/-- The two bands of labels need only satisfy these integer inequalities. -/
def InBands (L U x : ℕ) : Prop := L ≤ x ∧ (x ≤ U ∨ (U ^ 2 ≤ x ∧ x ≤ 2 * U ^ 2))

/-- In every triple, the third slot refers to the same new vertex `none`. -/
def tripleProduct {V : Type} (edges : Finset (V × V)) (q : Option V → ℕ) : ℕ :=
  ∏ e ∈ edges, q (some e.1) ^ (q (some e.2) * q none)

/-- Add the prime 2 as an auxiliary label. -/
def withAux {V : Type} (p : V → ℕ) : Option V → ℕ
  | none => 2
  | some v => p v

variable {V : Type} [Fintype V] [DecidableEq V]

/-- In the symmetric orientation of a cubic graph each vertex occurs as
an exponent exactly three times. Symmetry itself is unnecessary here. -/
def Cubic (edges : Finset (V × V)) : Prop :=
  ∀ v : V, (edges.filter fun e => e.2 = v).card = 3

def threshold (L U : ℕ) (p : V → ℕ) : ℕ :=
  L ^ (3 * ∑ v, p v) * U ^ (U^2)

def high (U : ℕ) (p : V → ℕ) : Finset V := univ.filter (fun v => U < p v)

def Independent (edges : Finset (V × V)) (S : Finset V) : Prop :=
  ∀ e ∈ edges, e.1 ∉ S ∨ e.2 ∉ S

theorem main :
    (∀ (I : Type) (s : Finset I) (a b : I → ℕ) (K W : ℕ),
      (∀ i ∈ s, 2 ≤ a i ∧ a i ≤ 2^W) →
      let r := Nat.log 2 K + 1
      ((∏ i ∈ s, a i ^ b i) < K ↔ (∏ i ∈ s, a i ^ min (b i) r) < K) ∧
      (∏ i ∈ s, a i ^ min (b i) r) ≤ 2 ^ (W * r * s.card)) ∧
    (∀ n : ℕ, 0 < n →
      ∃ (L U : ℕ) (small large : Finset ℕ),
        4 ≤ L ∧ L ≤ U ∧ 12*n < U ∧ 4096 ≤ U ∧ U ≤ 2*(128*n^2)^4 ∧
        U^n ≤ 2*L^n ∧ n ≤ small.card ∧ n ≤ large.card ∧
        (∀ p ∈ small, Nat.Prime p ∧ L ≤ p ∧ p ≤ U) ∧
        (∀ p ∈ large, Nat.Prime p ∧ U^2 ≤ p ∧ p ≤ 2*U^2)) ∧
    (∀ (A : Type) [Fintype A] (k L U : ℕ) (small large : Finset ℕ),
      k ≤ Fintype.card A → L ≤ U → 4096 ≤ U →
      Fintype.card A ≤ small.card → Fintype.card A ≤ large.card →
      (∀ p ∈ small, Nat.Prime p ∧ L ≤ p ∧ p ≤ U) →
      (∀ p ∈ large, Nat.Prime p ∧ U^2 ≤ p ∧ p ≤ 2*U^2) →
      ∃ p : A → ℕ, Function.Injective p ∧ (∀ i, (p i).Prime ∧ InBands L U (p i)) ∧
        (high U p).card = k) ∧
    ∀ (A : Type) [Fintype A] [DecidableEq A] (L U : ℕ) (p : A → ℕ),
      4 ≤ L → L ≤ U → 4096 ≤ U → 12 * Fintype.card A < U →
      U ^ Fintype.card A ≤ 2 * L ^ Fintype.card A →
      Function.Injective p → (∀ v, (p v).Prime ∧ InBands L U (p v)) →
      let K := threshold L U p
      (∀ v, p v ≤ 2*U^2) ∧ 0 < K ∧ K ≤ 2^(U * (6 * Fintype.card A * U^2 + U^2)) ∧
      Function.Injective (withAux p) ∧ (∀ v, (withAux p v).Prime) ∧
      ∀ edges : Finset (A × A), Cubic edges → (∀ e ∈ edges, e.1 ≠ e.2) →
        let yes := ∃ S : Finset A, S.card = (high U p).card ∧ Independent edges S
        ((∃ σ : Equiv.Perm A, pairProduct edges (p ∘ σ) < K) ↔ yes) ∧
        ((∃ σ : Equiv.Perm (Option A), tripleProduct edges (withAux p ∘ σ) < K^2) ↔ yes) ∧
        ∀ e ∈ edges, ∀ σ : Equiv.Perm (Option A),
          let q := withAux p ∘ σ
          q (some e.1) ≠ q (some e.2) ∧ q (some e.1) ≠ q none ∧ q (some e.2) ≠ q none := by
  sorry

end OMA.S_mo_206815
