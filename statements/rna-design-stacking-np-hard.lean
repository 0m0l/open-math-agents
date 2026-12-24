import Mathlib

/-!
# Is designing an RNA sequence for a given fold NP-hard in the stacking model?

Sources: https://drops.dagstuhl.de/storage/00lipics/lipics-vol390-wabi2026/LIPIcs.WABI.2026.12/LIPIcs.WABI.2026.12.pdf
(Boury, Bulteau and Ponty, 2026), https://doi.org/10.5281/zenodo.24676172
Problem page: https://lefttosolve.com/chemistry/p/rna-design-stacking-np-hard
Credit: @nlhoahiep

A secondary structure of length `n` is a set `T` of pairs `(i, j)` with `1 ≤ i`, `i + 1 < j ≤ n`, in which no position
occurs twice and no two pairs `(i, j), (k, l)` satisfy `i < k < j < l`. Its stacks are the pairs `(i, j) ∈ T` with
`(i + 1, j - 1) ∈ T`; `st(T)` is their number. `T` is admissible if every pair of `T` belongs to at least one stack, as
`(i, j)` or as `(i + 1, j - 1)`. A word `w` over `{A, C, G, U}` of length `n` is compatible with `T` if for every
`(i, j) ∈ T` the letters `w_i, w_j` form `A-U`, `G-C` or `G-U` in some order. `w` is a design for `T` if it is
compatible with `T` and every other admissible structure `T'` of length `n` compatible with `w` has `st(T') < st(T)`.
Question: is it NP-hard to decide, given `n` and an admissible `T`, whether `T` has a design? The answer counts as a
polynomial-time reduction from an NP-hard problem, or as a polynomial-time algorithm.

Formalisation: decision problems are languages of binary strings; polynomial time is Mathlib's
`Turing.TM2ComputableInPolyTime`. An instance is `encNat n` followed by the codes of the pairs of `T` (a duplicate-free
list), and a string that codes no admissible instance is a no-instance (recognising valid codes takes polynomial time).
A word of length `n` is a function on positions, of which only `1, …, n` are ever read. `main` states that the problem
is NP-hard or in P.
-/

namespace OMA.S_rna_design_stacking_np_hard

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

/-- The four bases. -/
inductive Base
  | A
  | C
  | G
  | U

/-- The allowed base pairs `A-U`, `G-C` and `G-U`, in either order. -/
def CanPair : Base → Base → Prop
  | Base.A, Base.U => True
  | Base.U, Base.A => True
  | Base.G, Base.C => True
  | Base.C, Base.G => True
  | Base.G, Base.U => True
  | Base.U, Base.G => True
  | _, _ => False

/-- `T` is a secondary structure of length `n`. -/
def IsStructure (n : ℕ) (T : Finset (ℕ × ℕ)) : Prop :=
  (∀ p ∈ T, 1 ≤ p.1 ∧ p.1 + 1 < p.2 ∧ p.2 ≤ n) ∧
  (∀ p ∈ T, ∀ q ∈ T, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
  ∀ p ∈ T, ∀ q ∈ T, ¬ (p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2)

/-- `st(T)`, the number of stacks. -/
def stackCount (T : Finset (ℕ × ℕ)) : ℕ :=
  (T.filter fun p => (p.1 + 1, p.2 - 1) ∈ T).card

/-- `T` is an admissible structure of length `n`: every pair lies in a stack, as its outer or its inner pair. -/
def IsAdmissible (n : ℕ) (T : Finset (ℕ × ℕ)) : Prop :=
  IsStructure n T ∧ ∀ p ∈ T, (p.1 + 1, p.2 - 1) ∈ T ∨ (p.1 - 1, p.2 + 1) ∈ T

/-- The word `w` (read at positions `1, …, n`) is compatible with `T`. -/
def IsCompatible (w : ℕ → Base) (T : Finset (ℕ × ℕ)) : Prop :=
  ∀ p ∈ T, CanPair (w p.1) (w p.2)

/-- `w` is a design for `T` among the admissible structures of length `n`. -/
def IsDesign (n : ℕ) (w : ℕ → Base) (T : Finset (ℕ × ℕ)) : Prop :=
  IsCompatible w T ∧ ∀ T', IsAdmissible n T' → IsCompatible w T' → T' ≠ T → stackCount T' < stackCount T

/-- The string coding the instance `(n, T)`, `T` given as a list of pairs. -/
def encInstance (n : ℕ) (T : List (ℕ × ℕ)) : List Bool :=
  encNat n ++ T.flatMap fun p => encNat p.1 ++ encNat p.2

/-- The yes-instances: admissible structures that have a design. -/
def RNADesign (s : List Bool) : Prop :=
  ∃ (n : ℕ) (T : List (ℕ × ℕ)), s = encInstance n T ∧ T.Nodup ∧ IsAdmissible n T.toFinset ∧
    ∃ w : ℕ → Base, IsDesign n w T.toFinset

/-- Design in the stacking model is NP-hard, or it is decidable in polynomial time. -/
theorem main : NPHard RNADesign ∨ InP RNADesign := by
  sorry

end OMA.S_rna_design_stacking_np_hard
