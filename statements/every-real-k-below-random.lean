import Mathlib

/-!
# Is every infinite sequence below a random one?

Source: https://arxiv.org/abs/2611.38265
Credit: @isturiz

Statement on the problem page: `K(s)` is the length of the shortest self-delimiting program for
the word `s`, and `x|n` is the word of the first `n` bits of the infinite sequence `x`. Is there for
every `x` a random sequence `y` (`K(y|n) ≥ n - constant` for all `n`) such that
`K(x|n) ≤ K(y|n) + constant` for all `n`?

Conventions, each fixed explicitly.
* Words are `List Bool`; an infinite binary sequence is `ℕ → Bool`; `x|n` is `initSeg x n`.
* A self-delimiting (prefix-free) machine is a partial computable function
  `M : List Bool →. List Bool` (Mathlib's `Partrec`, through the standard `Primcodable`
  encoding of `List Bool`) whose domain is prefix-free: no word of the domain is a proper prefix of
  another word of the domain.
* `K M s` is the length of a shortest program `p` with `M p = s`, as an element of `ℕ∞`
  (it is `⊤` when `M` never outputs `s`).
* `K(s)` is prefix-free Kolmogorov complexity, defined from an optimal prefix-free machine `U`:
  for every prefix-free machine `M` there is a constant `c` with `K U s ≤ K M s + c` for all `s`.
  Optimal machines exist, and any two of them give complexities that differ by a bounded amount,
  so the question does not depend on the choice: `main` states it for every optimal machine.
* Random means Levin-Chaitin random: `n ≤ K U (y|n) + c` for some constant `c` and all `n`.
  The two constants of the question are allowed to differ, and they may depend on `x` and `y`.
-/

namespace OMA.S_every_real_k_below_random

/-- A self-delimiting machine: a partial computable map on binary words with prefix-free domain. -/
def IsPrefixFreeMachine (M : List Bool →. List Bool) : Prop :=
  Partrec M ∧ ∀ p q : List Bool, (M p).Dom → (M q).Dom → p <+: q → p = q

/-- `K M s`: the length of a shortest program `p` with `M p = s` (`⊤` if there is none). -/
noncomputable def K (M : List Bool →. List Bool) (s : List Bool) : ℕ∞ :=
  ⨅ (p : List Bool) (_ : s ∈ M p), (p.length : ℕ∞)

/-- An optimal prefix-free machine: it is prefix-free and its complexity is at most that of any
prefix-free machine, up to an additive constant. -/
def IsOptimal (U : List Bool →. List Bool) : Prop :=
  IsPrefixFreeMachine U ∧
    ∀ M : List Bool →. List Bool, IsPrefixFreeMachine M → ∃ c : ℕ, ∀ s, K U s ≤ K M s + c

/-- `x|n`: the word of the first `n` bits of `x`. -/
def initSeg (x : ℕ → Bool) (n : ℕ) : List Bool :=
  List.ofFn fun i : Fin n => x i

theorem main :
    ∀ U : List Bool →. List Bool, IsOptimal U →
      ∀ x : ℕ → Bool, ∃ y : ℕ → Bool,
        (∃ c : ℕ, ∀ n : ℕ, (n : ℕ∞) ≤ K U (initSeg y n) + c) ∧
          ∃ d : ℕ, ∀ n : ℕ, K U (initSeg x n) ≤ K U (initSeg y n) + d := by
  sorry

end OMA.S_every_real_k_below_random
