import OMAStatements.S_mo_469005
import Mathlib

open scoped BigOperators TensorProduct

namespace OMA.P_mo_469005

theorem isIntegral_pi {R ι : Type} [CommRing R] [Finite ι]
    {E : ι → Type} [∀ i, CommRing (E i)] [∀ i, Algebra R (E i)]
    {x : ∀ i, E i} (hx : ∀ i, IsIntegral R (x i)) : IsIntegral R x := by
  classical
  letI := Fintype.ofFinite ι
  choose q hmonic hroot using hx
  refine ⟨∏ i, q i, Polynomial.monic_prod_of_monic _ _ (fun i _ => hmonic i), ?_⟩
  change Polynomial.aeval x (∏ i, q i) = 0
  funext i
  rw [Polynomial.aeval_pi_apply₂, map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hroot i)

end OMA.P_mo_469005

theorem OMA.solution : type_of% @OMA.S_mo_469005.main := by
  intro p hp K L hK hL aK aL bK bL tK tL fK fL ι hι E hE aE bE tE fE e
  let A := integralClosure ℤ_[p] K
  let B := integralClosure ℤ_[p] L
  let f := OMA.S_mo_469005.integerTensorMap p K L
  letI : Algebra (A ⊗[ℤ_[p]] B) (K ⊗[ℚ_[p]] L) := f.toRingHom.toAlgebra
  letI : IsScalarTower ℤ_[p] (A ⊗[ℤ_[p]] B) (K ⊗[ℚ_[p]] L) :=
    IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  haveI : Algebra.IsIntegral ℤ_[p] (A ⊗[ℤ_[p]] B) :=
    Algebra.IsIntegral.trans A
  let e₀ := e.restrictScalars ℤ_[p]
  change ∀ z : K ⊗[ℚ_[p]] L, IsIntegral (A ⊗[ℤ_[p]] B) z ↔
    ∀ i, IsIntegral ℤ_[p] (e₀ z i)
  intro z
  constructor
  · intro hz i
    have hz' : IsIntegral ℤ_[p] z := isIntegral_trans z hz
    exact hz'.map ((Pi.evalAlgHom ℤ_[p] E i).comp e₀.toAlgHom)
  · intro hz
    have hz' : IsIntegral ℤ_[p] (e₀ z) := OMA.P_mo_469005.isIntegral_pi hz
    have hz'' : IsIntegral ℤ_[p] z := by
      simpa using hz'.map e₀.symm.toAlgHom
    exact hz''.tower_top
