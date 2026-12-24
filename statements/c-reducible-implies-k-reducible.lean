import Mathlib

/-!
# Does "simpler" for plain programs imply "simpler" for self-delimiting ones?

Source: J. S. Miller and A. Nies, Randomness and computability: open questions, Bull. Symbolic
Logic 12 (2006); R. G. Downey and D. R. Hirschfeldt, Algorithmic Randomness and Complexity,
Springer 2010, Ch. 9.
Problem: https://lefttosolve.com/cs/p/c-reducible-implies-k-reducible
Credit: @nlhoahiep

`K(s)` is the length of the shortest self-delimiting program for the word `s`, and `x↾n` is the
word of the first `n` bits of the infinite sequence `x`. `C(s)` is the length of the shortest
ordinary program for `s`. If `C(x↾n) ≤ C(y↾n) + O(1)` for all `n`, is `K(x↾n) ≤ K(y↾n) + O(1)` for
all `n`?

Conventions:
* A machine is a partial computable function `M : List Bool →. List Bool` (Mathlib's
  `Partrec`); it is self-delimiting (prefix-free) when no word in its domain is a proper prefix of
  another word in its domain. `C_M(s)` (`K_M(s)` for prefix-free `M`) is the least length of a
  `p` with `M p = s`, `∞` if none. `C` and `K` are `C_U`, `K_U` for optimal machines `U` (plain,
  resp. prefix-free), which exist and are unique up to an additive constant.
* To avoid fixing `U`, the relations are stated through all machines. For sequences `x, y`,
  `C(x↾n) ≤ C(y↾n) + O(1)` holds if and only if for every machine `V` there are a machine `W` and
  a constant `c` such that every `V`-program `p` for `y↾n` gives a `W`-program for `x↾n` of length
  at most `|p| + c` (take `V = U` for one direction and `W = U` for the other). The same holds for
  `K` with prefix-free `V` and `W`.
* `main` states that `C`-reducibility implies `K`-reducibility for all sequences. Its negation
  answers the question too.
-/

namespace OMA.S_c_reducible_implies_k_reducible

/-- The first `n` bits of `x`. -/
def initSeg (x : ℕ → Bool) (n : ℕ) : List Bool :=
  List.ofFn fun i : Fin n => x i

/-- No word in the domain of `M` is a proper prefix of another one. -/
def PrefixFree (M : List Bool →. List Bool) : Prop :=
  ∀ p q, (M p).Dom → (M q).Dom → p <+: q → p = q

/-- `C_W(x↾n) ≤ C_V(y↾n) + c` for all `n` (with `C_V(y↾n) = ∞` when `V` has no program for
it): every `V`-program for `y↾n` gives a `W`-program for `x↾n` at most `c` bits longer. -/
def Dominates (W V : List Bool →. List Bool) (c : ℕ) (x y : ℕ → Bool) : Prop :=
  ∀ n p, initSeg y n ∈ V p → ∃ q, initSeg x n ∈ W q ∧ q.length ≤ p.length + c

/-- `x ≤_C y`: `C(x↾n) ≤ C(y↾n) + O(1)`. -/
def LeC (x y : ℕ → Bool) : Prop :=
  ∀ V : List Bool →. List Bool, Partrec V →
    ∃ (W : List Bool →. List Bool) (c : ℕ), Partrec W ∧ Dominates W V c x y

/-- `x ≤_K y`: `K(x↾n) ≤ K(y↾n) + O(1)`. -/
def LeK (x y : ℕ → Bool) : Prop :=
  ∀ V : List Bool →. List Bool, Partrec V → PrefixFree V →
    ∃ (W : List Bool →. List Bool) (c : ℕ), Partrec W ∧ PrefixFree W ∧ Dominates W V c x y

/-- `C`-reducibility implies `K`-reducibility: if `C(x↾n) ≤ C(y↾n) + O(1)` then
`K(x↾n) ≤ K(y↾n) + O(1)`. (A proof of the negation answers the question too.) -/
theorem main : ∀ x y : ℕ → Bool, LeC x y → LeK x y := by
  sorry

end OMA.S_c_reducible_implies_k_reducible
