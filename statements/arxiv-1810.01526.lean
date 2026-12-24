import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace OMA.S_arxiv_1810_01526

abbrev F₂ := ZMod 2

/-- Boyle, Lemma 3. The origin can be put at the initial corner of any square.
A grading-preserving retraction commuting with both differentials splits
off the square as a direct summand of the bicomplex. -/
theorem main : ∀ {V : Type*} [AddCommGroup V] [Module F₂ V]
    (C : ℤ × ℤ → Submodule F₂ V) [DirectSum.Decomposition C]
    (h v : V →ₗ[F₂] V)
    (hh : ∀ w, h (h w) = 0) (vv : ∀ w, v (v w) = 0)
    (comm : ∀ w, h (v w) = v (h w))
    (hGrade : ∀ i w, w ∈ C i → h w ∈ C (i.1 + 1, i.2))
    (vGrade : ∀ i w, w ∈ C i → v w ∈ C (i.1, i.2 + 1))
    (x : V), x ∈ C (0, 0) → h (v x) ≠ 0 →
    let S := Submodule.span F₂ ({x, h x, v x, h (v x)} : Set V)
    ∃ p : V →ₗ[F₂] V,
      (∀ w, p w ∈ S) ∧ (∀ w ∈ S, p w = w) ∧
      (∀ w, p (h w) = h (p w)) ∧ (∀ w, p (v w) = v (p w)) ∧
      (∀ i w, w ∈ C i → p w ∈ C i) := by
  sorry

end OMA.S_arxiv_1810_01526
