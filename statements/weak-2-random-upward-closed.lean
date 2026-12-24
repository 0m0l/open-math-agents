import Mathlib

/-!
# Is weak 2-randomness preserved by more complexity?

Source: https://arxiv.org/abs/2611.38265
Credit: @nlhoahiep

Question, as the problem states it: "K(s) is the length of the shortest self-delimiting program for
the word s, and x|n is the word of the first n bits of the infinite sequence x. A sequence is
weakly 2-random if it lies outside every null set that is an intersection of a computable sequence
of open sets, each a union of a computable list of cylinders. If x is weakly 2-random and
K(x|n) ≤ K(y|n) + constant for all n, is y weakly 2-random?"

Conventions:
* Sequences are `x : ℕ → Bool`; the cylinder of a word `σ` is the set of sequences extending it.
  A test is a computable `G : ℕ × ℕ → List Bool` (`Computable`): the `i`-th open set is the union
  of the cylinders of `G (i, j)` over `j`, and the set tested is their intersection. "Null" is for
  the fair-coin measure on `ℕ → Bool` (Mathlib's `Measure.infinitePi` of the uniform measure on
  `Bool`). `x` is weakly 2-random when it lies outside every null set of this form.
* `K` is a universal prefix-free complexity as in `IsUniversalK`: `K_f` for a partial computable
  machine `f` with prefix-free domain that produces every word, dominating every such machine up to
  a constant. `main` is stated for every such `K`.

`main` states the positive answer. Its negation is the negative answer.
-/

namespace OMA.S_weak_2_random_upward_closed

/-- A self-delimiting (prefix-free) machine: a partial computable map of bit strings whose domain
is an antichain for the prefix order, and which produces every word. -/
def IsMachine (f : List Bool →. List Bool) : Prop :=
  Partrec f ∧ (∀ p q, p ≠ q → (f p).Dom → (f q).Dom → ¬ p <+: q) ∧ ∀ s, ∃ p, s ∈ f p

/-- `K_f(s)`: the length of a shortest `f`-program for `s`. -/
noncomputable def KM (f : List Bool →. List Bool) (s : List Bool) : ℕ :=
  sInf {l | ∃ p : List Bool, p.length = l ∧ s ∈ f p}

/-- `K` is a universal prefix-free complexity: it is `K_f` for a machine `f`, and it dominates
every machine up to an additive constant. -/
def IsUniversalK (K : List Bool → ℕ) : Prop :=
  (∃ f, IsMachine f ∧ K = KM f) ∧ ∀ g, IsMachine g → ∃ c, ∀ s, K s ≤ KM g s + c

/-- `n` in binary, least significant bit first (`K(n)` is `K` of this word). -/
def binary (n : ℕ) : List Bool := (List.range (Nat.size n)).map n.testBit

/-- The initial segment of `x` of length `n` (its first `n` bits). -/
def initSeg (x : ℕ → Bool) (n : ℕ) : List Bool := List.ofFn fun i : Fin n => x i

/-- The fair-coin measure on `ℕ → Bool`. -/
noncomputable def coin : MeasureTheory.Measure (ℕ → Bool) :=
  MeasureTheory.Measure.infinitePi fun _ : ℕ => (PMF.uniformOfFintype Bool).toMeasure

/-- The sequences extending the word `σ`. -/
def cylinder (σ : List Bool) : Set (ℕ → Bool) :=
  {x | ∀ i : Fin σ.length, x i = σ.getD i false}

/-- The set tested by `G`: the intersection over `i` of the unions of the cylinders `G (i, j)`. -/
def tested (G : ℕ × ℕ → List Bool) : Set (ℕ → Bool) :=
  ⋂ i : ℕ, ⋃ j : ℕ, cylinder (G (i, j))

/-- `x` is weakly 2-random: it lies outside every null set of this form. -/
def WeaklyTwoRandom (x : ℕ → Bool) : Prop :=
  ∀ G : ℕ × ℕ → List Bool, Computable G → coin (tested G) = 0 → x ∉ tested G

/-- Weak 2-randomness is upward closed under prefix complexity. -/
theorem main : ∀ K : List Bool → ℕ, IsUniversalK K → ∀ x y : ℕ → Bool, WeaklyTwoRandom x →
    (∃ c, ∀ n, K (initSeg x n) ≤ K (initSeg y n) + c) → WeaklyTwoRandom y := by
  sorry

end OMA.S_weak_2_random_upward_closed
