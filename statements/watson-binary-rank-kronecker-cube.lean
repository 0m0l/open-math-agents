import Mathlib

/-!
# Binary rank of the Kronecker cube of Watson's 5 × 6 matrix

Source: https://arxiv.org/abs/2612.00585 (Theorem 3 and Section 7: the least k with br(M^⊗k) < 5^k lies between 3 and 27, so k = 3 is open), as asked in the community proposal https://lefttosolve.com/p/watson-binary-rank-kronecker-cube (the question)

For a 0/1 matrix T, the binary rank br(T) is the least number of all-ones combinatorial rectangles R' × C' that
partition the set of 1-entries of T (in the paper: a rectangle of T with row set R and column set C is a set R' × C'
with R' ⊆ R and C' ⊆ C; it is all-ones if T is 1 on every cell of it). Let

    M = 1 1 1 0 0 0
        1 0 0 1 1 0
        0 1 0 1 0 1
        0 0 1 0 1 1
        1 1 1 1 1 1

and let M^⊗3 = M ⊗ M ⊗ M be its 125 × 216 Kronecker cube. Question: is br(M^⊗3) = 125?

Since binary rank is submultiplicative under Kronecker products and br(M) = 5, the bound br(M^⊗3) ≤ 125 always
holds; the question is whether a partition into 124 or fewer rectangles exists. Watson (2016) conjectured
br(M^⊗k) = 5^k for all k; the paper shows that this fails for every k ≥ 27 and that br(M ⊗ M) = 25, so k = 3 is the
first undecided case.

Conventions:
- The yes/no question is stated in its positive form: main asserts br(M^⊗3) = 125, the value 5^3 of Watson's
  conjecture. A disproof of main shows that 124 or fewer rectangles suffice.
- Entries are natural numbers. `M` is the displayed 0/1 matrix, its rows indexed by Fin 5 and its columns by Fin 6 in
  the displayed order.
- The Kronecker product is Mathlib's `Matrix.kronecker`, with (A ⊗ B) (i₁, i₂) (j₁, j₂) = A i₁ j₁ * B i₂ j₂. The cube
  is (M ⊗ M) ⊗ M, with rows indexed by (Fin 5 × Fin 5) × Fin 5 (125 rows) and columns by (Fin 6 × Fin 6) × Fin 6
  (216 columns); listing the index triples lexicographically gives the usual 125 × 216 matrix M ⊗ M ⊗ M. Its entries
  are 0 or 1. Binary rank does not depend on how the rows and columns are ordered.
- A family of r combinatorial rectangles is a pair R, C : Fin r → Finset of row indices and of column indices, the
  j-th rectangle being R j × C j. `PartitionsOnes T R C` says that every rectangle is all-ones (T a b = 1 for all
  a ∈ R j and b ∈ C j) and that every 1-entry of T lies in exactly one rectangle; together these say that the
  rectangles partition the set of 1-entries. Empty rectangles are allowed: discarding them leaves a partition into
  fewer nonempty rectangles, so the least number is unchanged.
- `binaryRank T` is the infimum (sInf) of the set of r for which such a family exists. For the cube this set is
  nonempty (its 5832 one-entries as 1 × 1 rectangles), so sInf is its least element, not the junk value 0.

Not stated here: the facts quoted as background (br(M) = 5, submultiplicativity, br(M ⊗ M) = 25, failure for k ≥ 27)
and Watson's conjecture for other k.

Credit: @cenyejinxi
-/

namespace OMA.S_watson_binary_rank_kronecker_cube

/-- The `r` combinatorial rectangles `R j × C j` (row set `R j`, column set `C j`) partition the 1-entries of `T`:
every rectangle is all-ones in `T`, and every 1-entry of `T` lies in exactly one of them. -/
def PartitionsOnes {m n : Type*} (T : Matrix m n ℕ) {r : ℕ} (R : Fin r → Finset m)
    (C : Fin r → Finset n) : Prop :=
  (∀ j, ∀ a ∈ R j, ∀ b ∈ C j, T a b = 1) ∧
    ∀ a b, T a b = 1 → ∃! j, a ∈ R j ∧ b ∈ C j

/-- The binary rank br(T): the least number of all-ones combinatorial rectangles that partition the set of
1-entries of `T`. -/
noncomputable def binaryRank {m n : Type*} (T : Matrix m n ℕ) : ℕ :=
  sInf {r : ℕ | ∃ (R : Fin r → Finset m) (C : Fin r → Finset n), PartitionsOnes T R C}

/-- Watson's 5 × 6 matrix M. -/
def M : Matrix (Fin 5) (Fin 6) ℕ :=
  !![1, 1, 1, 0, 0, 0;
     1, 0, 0, 1, 1, 0;
     0, 1, 0, 1, 0, 1;
     0, 0, 1, 0, 1, 1;
     1, 1, 1, 1, 1, 1]

/-- The binary rank of the Kronecker cube M ⊗ M ⊗ M (a 125 × 216 matrix) is 125. -/
theorem main : binaryRank (Matrix.kronecker (Matrix.kronecker M M) M) = 125 := by
  sorry

end OMA.S_watson_binary_rank_kronecker_cube
