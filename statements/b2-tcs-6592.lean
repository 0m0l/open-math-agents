import Mathlib

/-!
# FPT versus W[1]

Source: R. G. Downey and M. R. Fellows, Fixed-parameter tractability and completeness II: On
completeness for W[1], Theoret. Comput. Sci. 141 (1995); TCS500 card TCS-6592
(https://vaclavrozhon.github.io/TCS500/).
Problem: https://lefttosolve.com/cs/p/b2-tcs-6592
Credit: @nlhoahiep

Does there exist one deterministic algorithm `A`, a total computable function
`f : ℕ → ℕ_{≥1}`, and an integer `c ≥ 0`, such that `A` decides whether `G` contains a `k`-clique
and uses at most `f(k) (N + 2)^c` steps for every encoded pair `(G, k)` of total bit length `N`?
The exponent `c` is independent of both `k` and `G`. Equivalently, is `FPT = W[1]` under
parameterized many-one reductions?

Conventions:
* Algorithms are Mathlib's `Turing.TM2ComputableAux Bool Bool` machines with finite stack
  alphabets; "uses at most `t` steps" is `Turing.TM2OutputsInTime` with bound `t`, the output
  being the single verdict bit.
* A graph on `{0, …, n-1}` is one bit per pair `i < j` (`true` = edge); `(G, k)` is encoded as `n`
  in unary followed by `false`, the edge bits row by row (`(0,1), (0,2), …, (1,2), …`), then `k` in
  unary followed by `false`.
* A `k`-clique is a set of `k` vertices that are pairwise adjacent.
* `f` is total computable in Mathlib's sense (`Computable`).
* `main` states that such an algorithm exists (`FPT = W[1]`). Its negation answers the question
  too.
-/

namespace OMA.S_b2_tcs_6592

/-- The vertex pairs `i < j`: the possible edges. -/
abbrev Pairs (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- `i` and `j` are adjacent in the graph `e`. -/
def Adj {n : ℕ} (e : Pairs n → Bool) (i j : Fin n) : Prop :=
  if h : i < j then e ⟨(i, j), h⟩ = true else if h' : j < i then e ⟨(j, i), h'⟩ = true else False

/-- `e` has a clique of size `k`. -/
def HasClique {n : ℕ} (e : Pairs n → Bool) (k : ℕ) : Prop :=
  ∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Adj e i j

/-- The input bits of `(G, k)`. -/
def encode {n : ℕ} (e : Pairs n → Bool) (k : ℕ) : List Bool :=
  List.replicate n true ++ [false] ++
    ((List.finRange n).flatMap fun i =>
      (List.finRange n).filterMap fun j => if h : i < j then some (e ⟨(i, j), h⟩) else none) ++
    List.replicate k true ++ [false]

/-- `k`-Clique is fixed-parameter tractable: one algorithm decides it within `f(k) (N + 2)^c`
steps. (A proof of the negation answers the question too.) -/
theorem main : ∃ (M : Turing.TM2ComputableAux Bool Bool) (f : ℕ → ℕ) (c : ℕ),
    (∀ s, Finite (M.tm.Γ s)) ∧ Computable f ∧ (∀ k, 1 ≤ f k) ∧
    ∀ (n : ℕ) (e : Pairs n → Bool) (k : ℕ), ∃ v : Bool, (v = true ↔ HasClique e k) ∧
      Nonempty (Turing.TM2OutputsInTime M.tm ((encode e k).map M.inputAlphabet.invFun)
        (some ([v].map M.outputAlphabet.invFun)) (f k * ((encode e k).length + 2) ^ c)) := by
  sorry

end OMA.S_b2_tcs_6592
