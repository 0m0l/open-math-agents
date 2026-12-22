import Mathlib

/-!
# The fastest growing function of given complexity

Source: https://mathoverflow.net/questions/354905 (Alexey Milovanov, 14 March 2020)
Credit: @sobrien032

"More precisely: Is there $C$ such that for every $d$ there exists $f$ with Kolmogorov
complexity at most $d + C$ such that for every $g$ with Kolmogorov complexity at most $d$
and for every $x \in \mathbb{N}$ it holds that $f(x) \ge g(x)$?"

"2) Is there a function $f$ with complexity not greater than $d + O(1)$ that  growing at
$\infty$  faster than any function in $\mathcal{F}_d$, i.e. there exists $C$ such that for
every $g \in \mathcal{F}_d$ and for every $x >C$ it holds that $f(x) \ge g(x)$?"

"3) Is there a rather small subset $F$ (say, $|F| = \text{poly}(d)$) of functions with
complexity not greater than $d + O(1)$  such that for every $g\in \mathcal{F}_d$ there
exists $f \in F$ that grows faster than $g$?"

`main` states the conjunction of the affirmative answers.

Conventions:
* Fix an optimal plain decompressor. Programs are finite binary strings, with the empty
  string included and no prefix-free constraint. Enumerate them by length and then
  lexicographically, starting at zero. There are exactly `2^(d+1)-1` programs of length
  at most `d`.
* A decompressor is a partially recursive function of the program and natural input.
  Optimality allows any other partially recursive decompressor to be simulated with
  constant additive description overhead. The claim is independent of the choice
  of optimal decompressor: changing machines shifts the input budget and the output
  budget by at most fixed constants.
* The functions under consideration are total. Having complexity at most `d` means
  one program of length at most `d` returns the function's value on every input.
* Every additive overhead is uniform in `d`. The cutoff in part 2 can depend on `d`
  and is common to all `g`. Part 3 uses eventual domination in the sense of part 2,
  with a cutoff allowed to depend on the pair. Replacing eventual weak inequality
  by strict inequality there gives the same existence question by adding one to
  each output, at fixed additional description cost.
* Polynomial size in part 3 means an upper bound `a * (d+1)^k` with fixed natural
  constants. The finite set is a set of functions. All three mathematical questions
  are included.
-/

namespace OMA.S_mo_354905

abbrev Machine := ℕ → ℕ →. ℕ

def short (d p : ℕ) : Prop := p < 2 ^ (d + 1) - 1

def optimal (U : Machine) : Prop :=
  Partrec₂ U ∧ ∀ V : Machine, Partrec₂ V → ∃ c : ℕ, ∀ p : ℕ,
    ∃ q : ℕ, (∀ d, short d p → short (d + c) q) ∧ U q = V p

def hasComplexity (U : Machine) (d : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ p, short d p ∧ ∀ x, U p x = Part.some (f x)

theorem main : ∀ U : Machine, optimal U →
    (∃ c : ℕ, ∀ d : ℕ, ∃ f : ℕ → ℕ, hasComplexity U (d + c) f ∧
      ∀ g : ℕ → ℕ, hasComplexity U d g → ∀ x : ℕ, g x ≤ f x) ∧
    (∃ c : ℕ, ∀ d : ℕ, ∃ f : ℕ → ℕ, hasComplexity U (d + c) f ∧
      ∃ b : ℕ, ∀ g : ℕ → ℕ, hasComplexity U d g → ∀ x > b, g x ≤ f x) ∧
    (∃ c a k : ℕ, ∀ d : ℕ, ∃ F : Finset (ℕ → ℕ),
      F.card ≤ a * (d + 1) ^ k ∧
      (∀ f ∈ F, hasComplexity U (d + c) f) ∧
      ∀ g : ℕ → ℕ, hasComplexity U d g →
        ∃ f ∈ F, ∃ b : ℕ, ∀ x > b, g x ≤ f x) := by
  sorry

end OMA.S_mo_354905
