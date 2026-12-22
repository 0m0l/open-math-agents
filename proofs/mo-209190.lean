import OMAStatements.S_mo_209190
import Mathlib

open OMA.S_mo_209190

private lemma S_eq {K V ι : Type} [Field K] [AddCommGroup V] [Module K V]
    (V_ : ι → Submodule K V) (A : Finset ι) : (⨆ i ∈ A, V_ i) = A.sup V_ :=
  (Finset.sup_eq_iSup A V_).symm

theorem OMA.solution : type_of% @OMA.S_mo_209190.main := by
  intro K V ι _ _ _ _ _ _ V_
  refine ⟨?_, ?_, ?_⟩
  · simp [rk]
  · intro A B h
    unfold rk
    rw [S_eq, S_eq, Nat.cast_le]
    exact Submodule.finrank_mono (Finset.sup_mono h)
  · intro A B
    unfold rk
    rw [S_eq, S_eq, S_eq, S_eq, Finset.sup_union]
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (A.sup V_) (B.sup V_)
    have h2 : Module.finrank K ↥((A ∩ B).sup V_) ≤ Module.finrank K ↥(A.sup V_ ⊓ B.sup V_) :=
      Submodule.finrank_mono (le_inf (Finset.sup_mono Finset.inter_subset_left)
        (Finset.sup_mono Finset.inter_subset_right))
    omega
