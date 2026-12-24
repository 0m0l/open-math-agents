import Mathlib

/-!
# Deterministic polynomial-time Exact Matching

Source: Papadimitriou and Yannakakis, The complexity of restricted spanning tree problems,
J. ACM 29 (1982); Mulmuley, Vazirani and Vazirani, Matching is as easy as matrix inversion,
Combinatorica 7 (1987), https://doi.org/10.1145/28395.383347 (randomized algorithm);
recent claims: https://arxiv.org/abs/2612.04427, https://arxiv.org/abs/2604.01571.
Reference: TCS500 (TCS-6511),
https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupC/Algorithms.lean#L78
Problem: https://lefttosolve.com/cs/p/e-det-exact-matching

EXACT MATCHING: given a (simple, undirected) graph whose edges are coloured red or blue and an
integer `k`, is there a perfect matching with exactly `k` red edges? The problem is in RP
(Mulmuley–Vazirani–Vazirani). Open question: is it in P, i.e. decidable by a deterministic
polynomial-time algorithm?

Conventions:
* A graph on the vertex set `Fin n` is given by Boolean adjacency matrices `adj` (all edges)
  and `red` (the red edges), with `adj` symmetric and irreflexive, `red` symmetric and
  `red i j = true → adj i j = true`; the other edges are blue.
* A perfect matching is a fixed-point-free involution `m : Fin n → Fin n` with
  `adj i (m i) = true` for all `i` (vertex `i` is matched to `m i`). It has exactly `k` red
  edges when exactly `2 * k` vertices `i` have `red i (m i) = true` (each edge has two ends).
* An instance is encoded as the bit string: `n` in unary (`n` times `true`, then `false`),
  the `n × n` matrix `adj` row by row, the `n × n` matrix `red` row by row, and then `k` in
  binary (`Nat.bits k`, least significant bit first). These encodings are polynomially
  equivalent to any standard encoding of the problem (`k > n / 2` is a trivial no-instance).
* `InP L`: some deterministic polynomial-time machine (Mathlib's
  `Turing.TM2ComputableInPolyTime` on `List Bool`, one output bit, finite stack alphabets)
  decides `L`. Bit strings that encode no instance are no-instances of the language.
* `main` states that Exact Matching is in P. Its negation (no deterministic polynomial-time
  algorithm) answers the question too.
-/

namespace OMA.S_e_det_exact_matching

/-- `f : List Bool → Bool` is computable in deterministic polynomial time by a finite-alphabet
TM2 machine. -/
def PolyTimeBool (f : List Bool → Bool) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool) (fun b : Bool => [b]) f,
    ∀ k, Finite (machine.tm.Γ k)

/-- Language `L ⊆ {0, 1}*` belongs to `P`. -/
def InP (L : List Bool → Prop) : Prop :=
  ∃ f : List Bool → Bool, PolyTimeBool f ∧ ∀ x : List Bool, L x ↔ f x = true

/-- The rows of an `n × n` Boolean matrix, concatenated. -/
def matrixBits (n : ℕ) (M : Fin n → Fin n → Bool) : List Bool :=
  (List.finRange n).flatMap fun i => (List.finRange n).map fun j => M i j

/-- Bit encoding of an instance `(n, adj, red, k)`. -/
def encode (n : ℕ) (adj red : Fin n → Fin n → Bool) (k : ℕ) : List Bool :=
  List.replicate n true ++ [false] ++ matrixBits n adj ++ matrixBits n red ++ Nat.bits k

/-- `adj` is a simple undirected graph and `red` a set of its edges. -/
def ValidInstance (n : ℕ) (adj red : Fin n → Fin n → Bool) : Prop :=
  (∀ i j, adj i j = adj j i) ∧ (∀ i, adj i i = false) ∧
    (∀ i j, red i j = red j i) ∧ (∀ i j, red i j = true → adj i j = true)

/-- The graph has a perfect matching with exactly `k` red edges. -/
def HasExactMatching (n : ℕ) (adj red : Fin n → Fin n → Bool) (k : ℕ) : Prop :=
  ∃ m : Fin n → Fin n, (∀ i, m (m i) = i) ∧ (∀ i, m i ≠ i) ∧ (∀ i, adj i (m i) = true) ∧
    (Finset.univ.filter fun i => red i (m i) = true).card = 2 * k

/-- The Exact Matching language: encodings of yes-instances. -/
def ExactMatching (x : List Bool) : Prop :=
  ∃ (n : ℕ) (adj red : Fin n → Fin n → Bool) (k : ℕ),
    ValidInstance n adj red ∧ x = encode n adj red k ∧ HasExactMatching n adj red k

/-- Exact Matching can be decided by a deterministic polynomial-time algorithm. (A proof of the
negation, that no such algorithm exists, also answers the question.) -/
theorem main : InP ExactMatching := by
  sorry

end OMA.S_e_det_exact_matching
