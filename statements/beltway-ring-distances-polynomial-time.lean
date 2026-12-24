import Mathlib

/-!
# Can cut sites on circular DNA be found quickly from all fragment lengths?

Sources: https://mcs.qut.ac.ir/article_719957.html (Nadimi, status of the circular problem),
https://hexagonmath.org/2612.00321 (Buhai, the line case), https://pmc.ncbi.nlm.nih.gov/articles/PMC11698667/
Problem page: https://lefttosolve.com/chemistry/p/beltway-ring-distances-polynomial-time
Credit: @nlhoahiep

An instance is a positive integer `L` and a list `D` of `n(n-1)` positive integers less than `L`, all written in
binary, with `n ≥ 2`. For a set `A` of `n` points in the circle `ℝ/Lℤ`, `Arc(A)` is the multiset of the `n(n-1)`
numbers in `(0, L)` that represent `a - b` modulo `L`, over ordered pairs of distinct points `a, b` of `A`. The question
is whether some `A` satisfies `Arc(A) = D` as multisets. Task: give an algorithm deciding this in time polynomial in the
length of the input, or prove that the problem is NP-hard.

Formalisation: decision problems are languages of binary strings; polynomial time is Mathlib's
`Turing.TM2ComputableInPolyTime`. An instance `(L, D)` is the string `encNat L ++ D.flatMap encNat`; a string that
codes no valid instance is a no-instance (recognising valid codes takes polynomial time). Points of `ℝ/Lℤ` are given by
real representatives `a i`, pairwise distinct modulo `L`, and `toIcoMod` gives the representative in `[0, L)`, here in
`(0, L)` since the points are distinct. `main` states that the problem is in P or NP-hard.
-/

namespace OMA.S_beltway_ring_distances_polynomial_time

/-- Self-delimiting binary code of a natural number: its binary digits, least significant first, each doubled, then
`true, false`. -/
def encNat (m : ℕ) : List Bool :=
  (m.bits.flatMap fun b => [b, b]) ++ [true, false]

/-- A language (a decision problem on binary strings) is decided by a Turing machine in polynomial time. -/
def InP (A : List Bool → Prop) : Prop :=
  ∃ f : List Bool → Bool, Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (fun b : Bool => [b]) f) ∧
    ∀ s, A s ↔ f s = true

/-- The string coding the pair `(s, c)`: `s` with every bit doubled, then `true, false`, then `c`. -/
def pairCode (s c : List Bool) : List Bool :=
  (s.flatMap fun b => [b, b]) ++ [true, false] ++ c

/-- `A` is in NP: a polynomial-time verifier accepts some certificate of polynomial length exactly for the strings of
`A`. -/
def InNP (A : List Bool → Prop) : Prop :=
  ∃ V : List Bool → Prop, InP V ∧ ∃ p : Polynomial ℕ,
    ∀ s, A s ↔ ∃ c : List Bool, c.length ≤ p.eval s.length ∧ V (pairCode s c)

/-- A polynomial-time many-one reduction from `A` to `B`. -/
def PolyReduces (A B : List Bool → Prop) : Prop :=
  ∃ f : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f) ∧
    ∀ s, A s ↔ B (f s)

/-- `B` is NP-hard: every language in NP reduces to it in polynomial time. -/
def NPHard (B : List Bool → Prop) : Prop :=
  ∀ A, InNP A → PolyReduces A B

/-- The string coding the instance `(L, D)`. -/
def encInstance (L : ℕ) (D : List ℕ) : List Bool :=
  encNat L ++ D.flatMap encNat

/-- `Arc(A)` for the points `a i` of `ℝ/Lℤ` (by real representatives): over ordered pairs `i ≠ j`, the representative
in `[0, L)` of `a i - a j` modulo `L`. -/
noncomputable def arcs {n : ℕ} (L : ℝ) (hL : 0 < L) (a : Fin n → ℝ) : Multiset ℝ :=
  (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2).val.map fun p => toIcoMod hL 0 (a p.1 - a p.2)

/-- The yes-instances of the circular (beltway) problem. -/
def Beltway (s : List Bool) : Prop :=
  ∃ (L : ℕ) (D : List ℕ) (n : ℕ), s = encInstance L D ∧ 2 ≤ n ∧ D.length = n * (n - 1) ∧
    (∀ d ∈ D, 0 < d ∧ d < L) ∧
    ∃ (hL : (0 : ℝ) < L) (a : Fin n → ℝ), (∀ i j, i ≠ j → toIcoMod hL 0 (a i - a j) ≠ 0) ∧
      arcs (L : ℝ) hL a = (D : Multiset ℕ).map fun d => (d : ℝ)

/-- The beltway problem with exact distances is decidable in polynomial time, or it is NP-hard. -/
theorem main : InP Beltway ∨ NPHard Beltway := by
  sorry

end OMA.S_beltway_ring_distances_polynomial_time
