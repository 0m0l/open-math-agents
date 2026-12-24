import Mathlib

/-!
# Affine and orientation-preserving classification of three skew lines in `ℝ^3`

Source: https://mathoverflow.net/questions/341358
Where the claims appear:
- Question comment [0]: for three mutually non-intersecting, mutually non-parallel affine lines
  in `ℝ^3`, there are no obstructions invariant under linear/affine transformations preventing any
  configuration from being taken to any other (in the generic case of linearly independent direction
  vectors).

This formalization establishes:
1. Exact determinant characterization of two affine lines in `ℝ^3` being skew (disjoint and
   non-parallel): `affLine p₁ v₁ ∩ affLine p₂ v₂ = ∅ ∧ LinearIndependent ℝ ![v₁, v₂] ↔
   det ![p₂ - p₁, v₁, v₂] ≠ 0`.
2. Verification that the standard triple `stdLine` (`(t, 0, 1)`, `(1, t, 0)`, `(0, 1, t)`) and its
   mirror reflection `mirrorLine` (`(t, 0, 1)`, `(-1, t, 0)`, `(0, 1, t)`) are pairwise skew with
   linearly independent direction vectors.
3. Transitivity of the full affine group `GL(3, ℝ) ⋉ ℝ^3` (Comment [0]): every ordered triple of
   pairwise skew lines in `ℝ^3` with linearly independent direction vectors is mapped onto `stdLine`
   by an invertible affine transformation.
4. Orientation-preserving refinement: `GL⁺(3, ℝ) ⋉ ℝ^3` has exactly two orbits on such triples,
   represented by `stdLine` and `mirrorLine`, and no orientation-preserving affine transformation
   maps `stdLine` onto `mirrorLine` even up to arbitrary permutation `σ ∈ S_3` and arbitrary line
   reparametrization (so the two chiralities remain distinct as unordered, unoriented triples).

Not formalized here: Milnor's triple linking number `μ̄` for closed `S^1` links or six-line
configurations mentioned in the question body and earlier comments.

Credit: @yhay81
-/

namespace OMA.S_mo_341358

/-- The affine line through `p` with direction `v` in `ℝ^3`. -/
def affLine (p v : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  {x | ∃ t : ℝ, x = p + t • v}

/-- Standard triple of mutually skew lines `(t, 0, 1)`, `(1, t, 0)`, `(0, 1, t)` in `ℝ^3`. -/
def stdLine : Fin 3 → Set (Fin 3 → ℝ)
  | 0 => affLine ![0, 0, 1] ![1, 0, 0]
  | 1 => affLine ![1, 0, 0] ![0, 1, 0]
  | 2 => affLine ![0, 1, 0] ![0, 0, 1]

/-- Mirror-reflected triple `(t, 0, 1)`, `(-1, t, 0)`, `(0, 1, t)` in `ℝ^3`. -/
def mirrorLine : Fin 3 → Set (Fin 3 → ℝ)
  | 0 => affLine ![0, 0, 1] ![1, 0, 0]
  | 1 => affLine ![-1, 0, 0] ![0, 1, 0]
  | 2 => affLine ![0, 1, 0] ![0, 0, 1]

/-- Two lines `(p₁, v₁)` and `(p₂, v₂)` are skew (disjoint and non-parallel). -/
def IsSkew (p₁ v₁ p₂ v₂ : Fin 3 → ℝ) : Prop :=
  affLine p₁ v₁ ∩ affLine p₂ v₂ = ∅ ∧ LinearIndependent ℝ ![v₁, v₂]

theorem main :
    (∀ (p₁ v₁ p₂ v₂ : Fin 3 → ℝ), v₁ ≠ 0 → v₂ ≠ 0 →
      (IsSkew p₁ v₁ p₂ v₂ ↔ Matrix.det ![p₂ - p₁, v₁, v₂] ≠ 0)) ∧
    (LinearIndependent ℝ (![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] : Fin 3 → Fin 3 → ℝ) ∧
      IsSkew ![0, 0, 1] ![1, 0, 0] ![1, 0, 0] ![0, 1, 0] ∧
      IsSkew ![1, 0, 0] ![0, 1, 0] ![0, 1, 0] ![0, 0, 1] ∧
      IsSkew ![0, 1, 0] ![0, 0, 1] ![0, 0, 1] ![1, 0, 0] ∧
      IsSkew ![0, 0, 1] ![1, 0, 0] ![-1, 0, 0] ![0, 1, 0] ∧
      IsSkew ![-1, 0, 0] ![0, 1, 0] ![0, 1, 0] ![0, 0, 1] ∧
      IsSkew ![0, 1, 0] ![0, 0, 1] ![0, 0, 1] ![1, 0, 0]) ∧
    (∀ (p v : Fin 3 → Fin 3 → ℝ),
      LinearIndependent ℝ v →
      (∀ i j : Fin 3, i ≠ j → IsSkew (p i) (v i) (p j) (v j)) →
      ∃ (A : Matrix.GeneralLinearGroup (Fin 3) ℝ) (b : Fin 3 → ℝ),
        ∀ i : Fin 3, (fun x => A.1.mulVec x + b) '' affLine (p i) (v i) = stdLine i) ∧
    (∀ (p v : Fin 3 → Fin 3 → ℝ),
      LinearIndependent ℝ v →
      (∀ i j : Fin 3, i ≠ j → IsSkew (p i) (v i) (p j) (v j)) →
      ∃ (A : Matrix.GeneralLinearGroup (Fin 3) ℝ) (b : Fin 3 → ℝ),
        0 < A.1.det ∧
        ((∀ i : Fin 3, (fun x => A.1.mulVec x + b) '' affLine (p i) (v i) = stdLine i) ∨
         (∀ i : Fin 3, (fun x => A.1.mulVec x + b) '' affLine (p i) (v i) = mirrorLine i))) ∧
    (¬ ∃ (A : Matrix.GeneralLinearGroup (Fin 3) ℝ) (b : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)),
      0 < A.1.det ∧
      ∀ i : Fin 3, (fun x => A.1.mulVec x + b) '' stdLine i = mirrorLine (σ i)) := by
  sorry

end OMA.S_mo_341358
