import Mathlib

/-!
# Output-polynomial hypergraph dualization (minimal transversals)

Source: M. L. Fredman and L. Khachiyan, On the complexity of dualization of monotone disjunctive
normal forms, J. Algorithms 21 (1996) (time `N^{o(log N)}`); T. Eiter and G. Gottlob,
Identifying the minimal transversals of a hypergraph and related problems, SIAM J. Comput. 24
(1995).
Reference: TCS500,
https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupC/Algorithms.lean#L59
Problem: https://lefttosolve.com/cs/p/hypergraph-dualization
Credit: @nlhoahiep

Is there a deterministic algorithm that lists all minimal transversals of a given hypergraph,
each exactly once, in time polynomial in the input size plus the output size?

Conventions:
* A hypergraph on the vertex set `Fin n` is a list of edges `H : List (Finset (Fin n))`
  (repeated or empty edges allowed). A transversal is a set meeting every edge; it is minimal if
  no proper subset is a transversal.
* Encoding: a natural number `k` is written self-delimiting (`code k`: the bits of `Nat.bits k`,
  each as `[true, b]`, then `[false, false]`); a set `S ⊆ Fin n` is its `n` membership bits. The
  input is `code n`, `code H.length`, then the edges; the output is `code L.length` then the sets
  of the list `L`. Bit strings that encode no hypergraph may get any output.
* Output-polynomial time: a deterministic TM2 machine (Mathlib's `Turing.TM2ComputableAux` on
  `List Bool`, finite stack alphabets) halts on input `x` with output `g x` within
  `p (|x| + |g x|)` steps, for a polynomial `p`.
* `main` states that some output-polynomial algorithm, on every hypergraph, outputs a list
  without repetitions of exactly its minimal transversals. Its negation answers the question too.
-/

namespace OMA.S_hypergraph_dualization

/-- `g` is computed by a finite-alphabet TM2 machine in time polynomial in the input length plus
the output length. -/
def OutputPolyTime (g : List Bool → List Bool) : Prop :=
  ∃ (M : Turing.TM2ComputableAux Bool Bool) (p : Polynomial ℕ), (∀ k, Finite (M.tm.Γ k)) ∧
    ∀ x : List Bool, Nonempty (Turing.TM2OutputsInTime M.tm (x.map M.inputAlphabet.invFun)
      (some ((g x).map M.outputAlphabet.invFun)) (p.eval (x.length + (g x).length)))

/-- `T` meets every edge of `H`. -/
def IsTransversal {n : ℕ} (H : List (Finset (Fin n))) (T : Finset (Fin n)) : Prop :=
  ∀ e ∈ H, (e ∩ T).Nonempty

/-- `T` is a transversal and no proper subset of `T` is one. -/
def IsMinimalTransversal {n : ℕ} (H : List (Finset (Fin n))) (T : Finset (Fin n)) : Prop :=
  IsTransversal H T ∧ ∀ S ⊂ T, ¬ IsTransversal H S

/-- Self-delimiting code of a natural number. -/
def code (k : ℕ) : List Bool :=
  (Nat.bits k).flatMap (fun b => [true, b]) ++ [false, false]

/-- The `n` membership bits of a set. -/
def setBits {n : ℕ} (S : Finset (Fin n)) : List Bool :=
  (List.finRange n).map fun i => decide (i ∈ S)

/-- Code of a list of sets: its length, then the sets. -/
def encodeSets {n : ℕ} (L : List (Finset (Fin n))) : List Bool :=
  code L.length ++ L.flatMap setBits

/-- Code of a hypergraph. -/
def encodeHypergraph (n : ℕ) (H : List (Finset (Fin n))) : List Bool :=
  code n ++ encodeSets H

/-- An output-polynomial algorithm lists the minimal transversals of every hypergraph, each
exactly once. (A proof of the negation answers the question too.) -/
theorem main : ∃ g : List Bool → List Bool, OutputPolyTime g ∧
    ∀ (n : ℕ) (H : List (Finset (Fin n))), ∃ L : List (Finset (Fin n)),
      g (encodeHypergraph n H) = encodeSets L ∧ L.Nodup ∧
        ∀ T, T ∈ L ↔ IsMinimalTransversal H T := by
  sorry

end OMA.S_hypergraph_dualization
