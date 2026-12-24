import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic

/-!
# Fubini--Study Orthogonality for Schubert Calculus

Source: https://mathoverflow.net/questions/277400

We use the finite model of the Hodge pairing in the basis of real harmonic Schubert forms.
For `Gr(rows, rows + cols)`, these forms are indexed by the partitions in the
`rows × cols` rectangle. The Plücker embedding induces a unitary-invariant
Fubini--Study metric. Its Kähler form is a positive multiple of the one-box Schubert
form whenever the Grassmannian has positive dimension. Poincaré duality pairs a
partition with its rotated complement.
For the metric whose Kähler form represents the one-box Schubert class, the Hodge star
sends a Schubert form to its Poincaré dual times the ratio of their hook products.
This is Theorem 1 of Künnemann and Tamvakis, *The Hodge star operator on Schubert forms*
(https://math.umd.edu/~harryt/papers/star.pdf).

Applying that formula to the empty diagram shows that the volume in this metric is the
reciprocal of the full rectangle's hook product. The invariant probability measure is
therefore Riemannian volume in this metric times that hook product. Scaling the metric
by `scale` divides the pointwise pairing in real degree `2 * boxCount` by
`scale ^ (2 * boxCount)`. The variable `mass` allows any positive normalization
of the invariant Haar measure. When the Grassmannian is a point, the empty diagram
gives the constant form 1 and the same formula has value `mass`.

The question is answered by proving orthogonality for every size and showing that
orthonormality does not hold in general, even when either normalization may vary.
-/

namespace OMA.S_mo_277400

open scoped BigOperators

/-- Weakly decreasing row lengths bounded by the width of the rectangle. -/
def SchubertIndex (rows cols : ℕ) :=
  {lengths : Fin rows → Fin (cols + 1) // Antitone lengths}

variable {rows cols : ℕ}

/-- Rotate the complement of a partition in the rectangle by 180 degrees. -/
def dual (shape : SchubertIndex rows cols) : SchubertIndex rows cols :=
  ⟨fun i => (shape.val i.rev).rev, fun _ _ h =>
    Fin.rev_le_rev.mpr (shape.property (Fin.rev_le_rev.mpr h))⟩

/-- The partition that fills the whole rectangle. -/
def rectangle (rows cols : ℕ) : SchubertIndex rows cols :=
  ⟨fun _ => Fin.last cols, fun _ _ _ => le_rfl⟩

/-- The number of boxes, which is half the real degree of the Schubert form. -/
def boxCount (shape : SchubertIndex rows cols) : ℕ :=
  ∑ i : Fin rows, (shape.val i).val

/-- The hook consists of the box, the boxes to its right, and the boxes below it. -/
def hookLength (shape : SchubertIndex rows cols) (i : Fin rows) (j : Fin cols) : ℕ :=
  1 + (∑ k : Fin cols, if j < k ∧ k.val < (shape.val i).val then 1 else 0)
    + (∑ k : Fin rows, if i < k ∧ j.val < (shape.val k).val then 1 else 0)

/-- Multiply the hook lengths of the boxes present in the partition. -/
def hookProduct (shape : SchubertIndex rows cols) : ℕ :=
  ∏ i : Fin rows, ∏ j : Fin cols,
    if j.val < (shape.val i).val then hookLength shape i j else 1

/-- The coefficient of the dual Schubert form under the Hodge star in the metric
normalized by the one-box Schubert class. -/
noncomputable def starCoefficient (shape : SchubertIndex rows cols) : ℝ :=
  (hookProduct shape : ℝ) / hookProduct (dual shape)

/-- The top-degree integral of the cup product of two Schubert classes. -/
noncomputable def poincarePair (shape other : SchubertIndex rows cols) : ℝ := by
  classical
  exact if shape = dual other then 1 else 0

/-- The integrated pointwise pairing of harmonic Schubert forms. -/
noncomputable def schubertPair (scale mass : ℝ) (shape other : SchubertIndex rows cols) : ℝ :=
  (mass * hookProduct (rectangle rows cols) / scale ^ (2 * boxCount other)) *
    (starCoefficient other * poincarePair shape (dual other))

/-- Every Schubert form has unit norm, and distinct Schubert forms are orthogonal. -/
def SchubertOrthonormal (rows cols : ℕ) (scale mass : ℝ) : Prop :=
  (∀ shape : SchubertIndex rows cols, schubertPair scale mass shape shape = 1) ∧
    (∀ shape other : SchubertIndex rows cols, shape ≠ other → schubertPair scale mass shape other = 0)

/-- The Schubert basis is orthogonal in every complex Grassmannian.
For any positive metric scale and Haar mass, orthonormality fails in general. -/
theorem main :
    (∀ (rows cols : ℕ) (scale mass : ℝ), 0 < scale → 0 < mass →
      ∀ shape other : SchubertIndex rows cols,
        shape ≠ other → schubertPair scale mass shape other = 0) ∧
    (∀ scale mass : ℝ, 0 < scale → 0 < mass →
      ¬ (∀ rows cols : ℕ, SchubertOrthonormal rows cols scale mass)) := by
  sorry

end OMA.S_mo_277400
