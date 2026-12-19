import OMAStatements.S_mo_429946
import Mathlib
-- Credit: @pankajarm

theorem OMA.x203w7_poly (R σ : Type) [CommRing R] :
    OMA.S_mo_429946.IsFormallySmooth R (MvPolynomial σ R) := by
  intro B _ _ I _ φ
  choose f hf using fun i => Ideal.Quotient.mk_surjective (φ (MvPolynomial.X i))
  refine ⟨MvPolynomial.aeval f, ?_⟩
  apply MvPolynomial.algHom_ext
  intro i
  simp [hf]

theorem OMA.x203w7_comp (R A B : Type) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    (hA : OMA.S_mo_429946.IsFormallySmooth R A) (hB : OMA.S_mo_429946.IsFormallySmooth A B) :
    OMA.S_mo_429946.IsFormallySmooth R B := by
  intro C _ _ I hI φ
  obtain ⟨ψA, hψA⟩ := hA C I hI (φ.comp (IsScalarTower.toAlgHom R A B))
  have hψA' : ∀ a : A, Ideal.Quotient.mk I (ψA a) = φ (algebraMap A B a) := by
    intro a
    have := congrArg (fun g : A →ₐ[R] C ⧸ I => g a) hψA
    simpa using this
  letI : Algebra A C := ψA.toRingHom.toAlgebra
  let φ' : B →ₐ[A] C ⧸ I :=
    { φ.toRingHom with
      commutes' := fun a => by
        show φ (algebraMap A B a) = Ideal.Quotient.mk I (ψA a)
        rw [hψA'] }
  obtain ⟨ψ, hψ⟩ := hB C I hI φ'
  have hψc : ∀ a : A, ψ (algebraMap A B a) = ψA a := fun a => ψ.commutes a
  let ψR : B →ₐ[R] C :=
    { ψ.toRingHom with
      commutes' := fun r => by
        show ψ (algebraMap R B r) = algebraMap R C r
        rw [IsScalarTower.algebraMap_apply R A B, hψc, ψA.commutes] }
  refine ⟨ψR, ?_⟩
  ext b
  have := congrArg (fun g : B →ₐ[A] C ⧸ I => g b) hψ
  exact this

theorem OMA.solution : type_of% @OMA.S_mo_429946.main :=
  ⟨fun R σ _ => OMA.x203w7_poly R σ, fun R A B _ _ _ _ _ _ _ hA hB => OMA.x203w7_comp R A B hA hB⟩
