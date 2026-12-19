import OMAStatements.S_mo_346025
import Mathlib

open CategoryTheory

namespace OMA.Aux346025

theorem hom_le {k : Type} [Field k] (C : HomologicalComplex (ModuleCat.{0} k) (ComplexShape.up ℤ))
    (i : ℤ) [FiniteDimensional k (C.X i)] :
    Module.finrank k (C.homology i) ≤ Module.finrank k (C.X i) := by
  have hm : Function.Injective (C.iCycles i).hom :=
    (ModuleCat.mono_iff_injective (C.iCycles i)).1 inferInstance
  have he : Function.Surjective (C.homologyπ i).hom :=
    (ModuleCat.epi_iff_surjective (C.homologyπ i)).1 inferInstance
  have : Module.Finite k (C.cycles i) := Module.Finite.of_injective _ hm
  have h1 := LinearMap.finrank_le_finrank_of_injective hm
  have h2 := LinearMap.finrank_range_le (C.homologyπ i).hom
  rw [LinearMap.range_eq_top.mpr he, finrank_top] at h2
  omega

abbrev G := Multiplicative (ZMod 2 × ZMod 2)

theorem ext_ge : 2 ≤ Module.finrank (ZMod 2)
    (((Ext (ZMod 2) (Rep.{0} (ZMod 2) G) 1).obj
      (Opposite.op (Rep.trivial (ZMod 2) G (ZMod 2)))).obj (Rep.trivial (ZMod 2) G (ZMod 2))) := by
  let A := Rep.trivial (ZMod 2) G (ZMod 2)
  let e := ((groupCohomologyIsoExt A 1).symm ≪≫ groupCohomology.H1IsoOfIsTrivial A).toLinearEquiv
  rw [e.finrank_eq]
  show 2 ≤ Module.finrank (ZMod 2) (Additive G →+ ZMod 2)
  have : Finite (Additive G →+ ZMod 2) := Finite.of_injective _ DFunLike.coe_injective
  have : Module.Finite (ZMod 2) (Additive G →+ ZMod 2) := Module.Finite.of_finite
  let eq := (AddEquiv.additiveMultiplicative (ZMod 2 × ZMod 2)).toAddMonoidHom
  let f1 : Additive G →+ ZMod 2 := (AddMonoidHom.fst (ZMod 2) (ZMod 2)).comp eq
  let f2 : Additive G →+ ZMod 2 := (AddMonoidHom.snd (ZMod 2) (ZMod 2)).comp eq
  have hli : LinearIndependent (ZMod 2) ![f1, f2] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have e1 := congrArg (fun φ : Additive G →+ ZMod 2 =>
      φ (Additive.ofMul (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2)))) hst
    have e2 := congrArg (fun φ : Additive G →+ ZMod 2 =>
      φ (Additive.ofMul (Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2)))) hst
    simp [f1, f2, eq, AddEquiv.additiveMultiplicative] at e1 e2
    exact ⟨e1, e2⟩
  simpa using hli.fintype_card_le_finrank

theorem tate_le : Module.finrank (ZMod 2)
    (tateCohomology ((Rep.ihom (Rep.trivial (ZMod 2) G (ZMod 2))).obj
      (Rep.trivial (ZMod 2) G (ZMod 2))) 0) ≤ 1 := by
  let A' := (Rep.ihom (Rep.trivial (ZMod 2) G (ZMod 2))).obj (Rep.trivial (ZMod 2) G (ZMod 2))
  let e1 : ((Fin 0 → G) → (ZMod 2 →ₗ[ZMod 2] ZMod 2)) ≃ₗ[ZMod 2] (ZMod 2 →ₗ[ZMod 2] ZMod 2) :=
    LinearEquiv.funUnique (Fin 0 → G) (ZMod 2) (ZMod 2 →ₗ[ZMod 2] ZMod 2)
  let e2 : (ZMod 2 →ₗ[ZMod 2] ZMod 2) ≃ₗ[ZMod 2] ZMod 2 :=
    LinearMap.ringLmapEquivSelf (ZMod 2) (ZMod 2) (ZMod 2)
  let e := e1.trans e2
  have hX : FiniteDimensional (ZMod 2) ((tateComplex A').X 0) := by
    show FiniteDimensional (ZMod 2) ((Fin 0 → G) → (ZMod 2 →ₗ[ZMod 2] ZMod 2))
    exact LinearEquiv.finiteDimensional e.symm
  have hr : Module.finrank (ZMod 2) ((tateComplex A').X 0) = 1 := by
    show Module.finrank (ZMod 2) ((Fin 0 → G) → (ZMod 2 →ₗ[ZMod 2] ZMod 2)) = 1
    rw [e.finrank_eq, Module.finrank_self]
  have := hom_le (tateComplex A') 0
  rw [hr] at this
  exact this

end OMA.Aux346025

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346025.main) := by
  intro h
  have h0 := h (ZMod 2) OMA.Aux346025.G (Rep.trivial (ZMod 2) OMA.Aux346025.G (ZMod 2)) 0
  apply absurd h0
  rw [not_le]
  exact lt_of_le_of_lt OMA.Aux346025.tate_le
    (lt_of_lt_of_le (by norm_num) OMA.Aux346025.ext_ge)
