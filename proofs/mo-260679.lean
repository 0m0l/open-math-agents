import OMAStatements.S_mo_260679

open OMA.S_mo_260679

namespace OMA.Mo260679

private theorem contradictionAtTwo {K : Type*} [Field K] (I : Irrep K)
    (hq : IsIrrepQuotient K (weylRep K 2 0) I)
    (hsimple : IsSimpleModule (MonoidAlgebra K (GL (Fin 2) K))
      (weylRep K 2 0).asModule ↔ 2 < 2) : False := by
  let := I.addCommGroup
  let := I.module
  have : IsSimpleModule (MonoidAlgebra K (GL (Fin 2) K)) I.rep.asModule := I.simple
  let ρ := weylRep K 2 0
  obtain ⟨f, hf, hsurj⟩ : IsQuotient K ρ I.rep := hq
  let F : I.rep.asModule →ₗ[MonoidAlgebra K (GL (Fin 2) K)] ρ.asModule :=
    Representation.IntertwiningMap.equivLinearMapAsModule I.rep ρ
      (f.intertwiningMap_of_isIntertwiningMap I.rep ρ hf)
  have hF : Function.Surjective F := hsurj
  let x : SymPow K 2 := ⟨MvPolynomial.X (0 : Fin 2) ^ 2, by
    rw [MvPolynomial.mem_homogeneousSubmodule]
    exact (MvPolynomial.isHomogeneous_X (R := K) (0 : Fin 2)).pow 2⟩
  have hx : (ρ.asModuleEquiv.symm x : ρ.asModule) ≠ 0 := by
    intro hz
    have hz' : x = 0 := by simpa using congrArg ρ.asModuleEquiv hz
    exact (pow_ne_zero 2 (MvPolynomial.X_ne_zero (R := K) (0 : Fin 2)))
      (congrArg Subtype.val hz')
  have hF₀ : F ≠ 0 := by
    intro hz
    obtain ⟨y, hy⟩ := hF (ρ.asModuleEquiv.symm x)
    exact hx (by simpa [hz] using hy.symm)
  have hFinj : Function.Injective F :=
    LinearMap.injective_of_ne_zero (R := MonoidAlgebra K (GL (Fin 2) K))
      (M := I.rep.asModule) (N := ρ.asModule) hF₀
  have hs : IsSimpleModule (MonoidAlgebra K (GL (Fin 2) K)) ρ.asModule :=
    IsSimpleModule.congr (LinearEquiv.ofBijective F ⟨hFinj, hF⟩).symm
  exact Nat.lt_irrefl 2 (hsimple.mp hs)

end OMA.Mo260679

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_260679.main) := by
  intro h
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨⟨L, hL, _, _⟩, hsimple⟩ :=
    h (AlgebraicClosure (ULift.{_} (ZMod 2))) 2
  exact OMA.Mo260679.contradictionAtTwo (L (2, 0)) (hL (2, 0)) (hsimple 2 0)
