import OMAStatements.S_mo_279402
import Mathlib

open Polynomial AdjoinRoot

theorem OMA.solution : type_of% @OMA.S_mo_279402.main := by
  intro k _
  dsimp only
  let p : k[X] := X ^ 2
  have ht : root p ^ 2 = 0 := by
    simpa [p] using eval₂_root p
  refine ⟨ht, ?_, ?_⟩
  · intro A _ _ a ha
    let i : k →ₐ[k] A := Algebra.ofId k A
    have he : eval₂ i.toRingHom a p = 0 := by simpa [p] using ha
    refine ⟨liftAlgHom p i a he, liftAlgHom_root p i a he, ?_⟩
    intro g hg
    apply AdjoinRoot.algHom_ext
    exact hg.trans (liftAlgHom_root p i a he).symm
  · intro h
    have hz := h.eq_zero (root p) ⟨2, ht⟩
    rw [← mk_X] at hz
    have hd := Polynomial.natDegree_le_of_dvd (mk_eq_zero.mp hz) Polynomial.X_ne_zero
    simp [p] at hd

