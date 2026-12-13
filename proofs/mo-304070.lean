import OMAStatements.S_mo_304070
import Mathlib

/-!
Direct computation. Symmetry and associativity are polynomial identities once the vector
entries of the product are evaluated. Nondegeneracy: pairing u with the four basis vectors
returns u 0, u 3, u 2 and u 1, so all coordinates vanish.
-/

theorem OMA.solution : type_of% @OMA.S_mo_304070.main := by
  intro K _
  have m0 : ∀ u v : Fin 4 → K, OMA.S_mo_304070.mul K u v 0 = u 0 * v 0 := fun _ _ => rfl
  have m1 : ∀ u v : Fin 4 → K, OMA.S_mo_304070.mul K u v 1 = u 0 * v 1 + u 1 * v 0 :=
    fun _ _ => rfl
  have m2 : ∀ u v : Fin 4 → K, OMA.S_mo_304070.mul K u v 2 = u 0 * v 2 + u 2 * v 0 :=
    fun _ _ => rfl
  have m3 : ∀ u v : Fin 4 → K, OMA.S_mo_304070.mul K u v 3 =
      u 0 * v 3 + u 3 * v 0 + u 1 * v 2 + u 2 * v 1 := fun _ _ => rfl
  refine ⟨fun u v => ?_, fun u v w => ?_, fun u h => ?_⟩
  · unfold OMA.S_mo_304070.pairing
    ring
  · unfold OMA.S_mo_304070.pairing
    simp only [m0, m1, m2, m3]
    ring
  · have e0 : u 0 = 0 := by
      have e := h ![0, 0, 0, 1]
      have hp : OMA.S_mo_304070.pairing K u ![0, 0, 0, 1] = u 0 := by
        show u 0 * 1 + u 3 * 0 + u 1 * 0 + u 2 * 0 = u 0
        ring
      rw [hp] at e
      exact e
    have e3 : u 3 = 0 := by
      have e := h ![1, 0, 0, 0]
      have hp : OMA.S_mo_304070.pairing K u ![1, 0, 0, 0] = u 3 := by
        show u 0 * 0 + u 3 * 1 + u 1 * 0 + u 2 * 0 = u 3
        ring
      rw [hp] at e
      exact e
    have e1 : u 1 = 0 := by
      have e := h ![0, 0, 1, 0]
      have hp : OMA.S_mo_304070.pairing K u ![0, 0, 1, 0] = u 1 := by
        show u 0 * 0 + u 3 * 0 + u 1 * 1 + u 2 * 0 = u 1
        ring
      rw [hp] at e
      exact e
    have e2 : u 2 = 0 := by
      have e := h ![0, 1, 0, 0]
      have hp : OMA.S_mo_304070.pairing K u ![0, 1, 0, 0] = u 2 := by
        show u 0 * 0 + u 3 * 0 + u 1 * 0 + u 2 * 1 = u 2
        ring
      rw [hp] at e
      exact e
    funext i
    fin_cases i
    exacts [e0, e1, e2, e3]
