import OMAStatements.S_mo_218732
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.StdBasis

open OMA.S_mo_218732 TensorProduct

namespace OMA.P_mo_218732

theorem determinant {B M : Type} [CommRing B] [AddCommGroup M] [Module B M]
    {n : ℕ} (e : M ≃ₗ[B] (Fin n → B)) :
    Nonempty ((⋀[B]^n (Module.Dual B M)) ≃ₗ[B] B) := by
  classical
  letI : Unique (Set.powersetCard (Fin n) n) :=
    { default := ⟨Finset.univ, by simp⟩
      uniq := fun s => Subtype.ext (Finset.eq_univ_of_card _ (by simpa using s.prop)) }
  let b := (Pi.basisFun B (Fin n)).map e.symm
  exact ⟨(b.dualBasis.exteriorPower n).equivFun.trans
    (LinearEquiv.piUnique B (fun _ : Set.powersetCard (Fin n) n => B))⟩

end OMA.P_mo_218732

theorem OMA.solution : type_of% @OMA.S_mo_218732.main := by
  intro R T _ _ _ _ I n c
  let e₁ := I.tensorCotangentEquiv R T
  let e₂ := (c.restrictScalars R).baseChange R T
  let e₃ := TensorProduct.piRight R T T (fun _ : Fin n => R ⧸ I)
  let e := e₁.symm.trans (e₂.trans e₃)
  refine ⟨e, ?_, ?_⟩
  · intro t x i
    change e₃ (e₂ (e₁.symm (e₁ (t ⊗ₜ[R] x)))) i = _
    rw [e₁.symm_apply_apply]
    simp [e₂, e₃]
  · letI := e.toAddEquiv.module (T ⊗[R] (R ⧸ I))
    refine ⟨?_, OMA.P_mo_218732.determinant (e.toAddEquiv.linearEquiv _)⟩
    first
    | exact e.isScalarTower (T ⊗[R] (R ⧸ I))
    | constructor
      intro a b m
      apply e.injective
      change e (e.symm ((a • b) • e m)) = e (a • e.symm (b • e m))
      simp only [LinearEquiv.apply_symm_apply, LinearEquiv.map_smul, smul_assoc]
