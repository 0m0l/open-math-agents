import OMAStatements.S_mo_434874
import Mathlib

-- MathOverflow 434874, the score-3 comment on the question. Sign is invariant under relabelling the points
-- (Perm.sign_permCongr), and the block permutation id × σ is prodCongrRight of the constant
-- family σ, whose sign is the product of n copies of sign σ. For n = 2, (±1)^2 = 1.

namespace OMA.Proof_mo_434874

open Equiv OMA.S_mo_434874

lemma sign_phi (n k : ℕ) (σ : Perm (Fin (n ^ k))) :
    Perm.sign (phi n k σ) = Perm.sign σ ^ n := by
  unfold phi
  rw [Perm.sign_permCongr]
  have h : prodCongr (Equiv.refl (Fin n)) σ = Equiv.prodCongrRight (fun _ => σ) := by
    ext p <;> simp
  rw [h, Perm.sign_prodCongrRight, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem main_proof :
    (∀ (n k : ℕ) (σ : Perm (Fin (n ^ k))), Perm.sign (phi n k σ) = Perm.sign σ ^ n) ∧
    ∀ (k : ℕ) (σ : Perm (Fin (2 ^ k))), Perm.sign (phi 2 k σ) = 1 := by
  refine ⟨sign_phi, fun k σ => ?_⟩
  rw [sign_phi]
  exact Int.units_sq _

end OMA.Proof_mo_434874

open OMA.Proof_mo_434874 in
theorem OMA.solution : type_of% @OMA.S_mo_434874.main := main_proof
