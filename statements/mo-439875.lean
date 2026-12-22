import Mathlib

/-!
# Toric decompositions of multipartitions

Source: https://mathoverflow.net/questions/439875/toric-decomposition-of-multipartitions
Credit: @betaww

In Question 1 the author asks for a criterion. For any prescribed family of
distinct admissible pairs, we give a rational cone test. Subtract the target from
each column of pooled row counts, obtaining columns u_j. A positive integer
dependence exists exactly when -∑u_j is a nonnegative rational combination
of the columns. Indeed, subtract one from every positive integer weight. In the
other direction add one to every rational coefficient and clear denominators.
For fixed k the possible supports are finite, since each component of τ
partitions its index and the corresponding component of λ fits inside it.

Question 2 asks whether every support-minimal decomposition with primitive
weights and more than one term has exactly two terms. We keep the universal
assertion as asked, including the author's final minimality condition. The source
comments also exclude the target itself as a summand. Distinct pairs may still
have equal pooled row counts.
-/

namespace OMA.S_mo_439875

open scoped BigOperators

/-- A pair of k-multipartitions. Each list records its component's row lengths. -/
abbrev DiagramPair (k : ℕ) := (Fin k → List ℕ) × (Fin k → List ℕ)

def partitionRows (L : List ℕ) : Prop :=
  L.Pairwise (· ≥ ·) ∧ ∀ a ∈ L, 0 < a

/-- The second diagram in position j partitions j+1. Forall₂ gives both
equal row counts and rowwise containment, with the longest row first. -/
def Admissible {k : ℕ} (P : DiagramPair k) : Prop :=
  Function.Injective P.1 ∧ ∀ j,
    partitionRows (P.1 j) ∧ partitionRows (P.2 j) ∧ (P.2 j).sum = j.val + 1 ∧
      List.Forall₂ (· ≤ ·) (P.1 j) (P.2 j)

/-- Pooled multiplicity of a row of width d.2+1, separately for λ and τ.
Every row of an admissible pair has width between 1 and k. -/
def rowCount {k : ℕ} (P : DiagramPair k) (d : Bool × Fin k) : ℤ :=
  ∑ j : Fin k, (((if d.1 then P.2 else P.1) j).count (d.2.val + 1) : ℤ)

/-- Equality of both weighted Young diagrams, expressed by their row counts. -/
def Balanced {k r : ℕ} (P : DiagramPair k) (v : Fin r → DiagramPair k)
    (a : Fin r → ℕ) : Prop :=
  ∀ d, ∑ j, (a j : ℤ) * (rowCount (v j) d - rowCount P d) = 0

/-- Any nonzero nonnegative weighting giving the same target must use the whole
specified family. In particular the weights may change on a proper subset. -/
def Minimal {k r : ℕ} (P : DiagramPair k) (v : Fin r → DiagramPair k) : Prop :=
  ∀ b : Fin r → ℕ, (∃ j, b j ≠ 0) → Balanced P v b → ∀ j, 0 < b j

/-- The assertion asked about in Question 2, including the author's minimality edit. -/
def BinaryDecomposition : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (P : DiagramPair k), Admissible P →
    ∀ (r : ℕ), 1 < r → ∀ (v : Fin r → DiagramPair k),
      Function.Injective v → (∀ j, Admissible (v j)) → (∀ j, v j ≠ P) →
      ∀ (a : Fin r → ℕ),
      (∀ j, 0 < a j) → Finset.univ.gcd a = 1 → Balanced P v a → Minimal P v → r = 2

/-- The column of row multiplicity differences for one proposed summand. -/
def centeredRows {k r : ℕ} (P : DiagramPair k) (v : Fin r → DiagramPair k)
    (j : Fin r) (d : Bool × Fin k) : ℚ :=
  (rowCount (v j) d : ℚ) - rowCount P d

/-- A criterion for Question 1 on each proposed family. The coordinates test both
pooled diagrams simultaneously. Cone membership is a finite rational linear
feasibility problem with nonnegative variables. -/
def ConeClassification : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (P : DiagramPair k), Admissible P →
    ∀ (r : ℕ), 0 < r → ∀ (v : Fin r → DiagramPair k),
      Function.Injective v → (∀ j, Admissible (v j)) → (∀ j, v j ≠ P) →
      ((∃ a : Fin r → ℕ, (∀ j, 0 < a j) ∧ Balanced P v a) ↔
        -(∑ j, centeredRows P v j) ∈ Submodule.span ℚ≥0 (Set.range (centeredRows P v)))

/-- The fixed-support criterion of Question 1 and the binary claim of Question 2. -/
theorem main : ConeClassification ∧ BinaryDecomposition := by
  sorry

end OMA.S_mo_439875
