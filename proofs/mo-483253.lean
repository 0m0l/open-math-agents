import OMAStatements.S_mo_483253
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry

open OMA.S_mo_483253

private lemma not_finiteDimensional_strongDual {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : ¬ FiniteDimensional ℝ E) : ¬ FiniteDimensional ℝ (StrongDual ℝ E) := by
  intro hF
  have hDual : FiniteDimensional ℝ (Module.Dual ℝ (StrongDual ℝ E)) := inferInstance
  have hDD : FiniteDimensional ℝ (StrongDual ℝ (StrongDual ℝ E)) :=
    Module.Finite.of_injective (ContinuousLinearMap.coeLM ℝ)
      (fun a b h => ContinuousLinearMap.ext fun x => congrFun (congrArg DFunLike.coe h) x)
  have hE' : FiniteDimensional ℝ E :=
    FiniteDimensional.of_injective (NormedSpace.inclusionInDoubleDualLi ℝ (E := E)).toLinearMap
      (NormedSpace.inclusionInDoubleDualLi ℝ (E := E)).injective
  exact hE hE'

private lemma decomposable_strongDual {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : Decomposable X) : Decomposable (StrongDual ℝ X) := by
  obtain ⟨P, hPP, hrange, hker⟩ := hX
  let Q : StrongDual ℝ X →L[ℝ] StrongDual ℝ X :=
    LinearMap.mkContinuous
      { toFun := fun f => f.comp P
        map_add' := fun f g => by ext x; simp
        map_smul' := fun c f => by ext x; simp }
      ‖P‖
      (fun f => by
        change ‖f.comp P‖ ≤ ‖P‖ * ‖f‖
        exact (ContinuousLinearMap.opNorm_comp_le f P).trans (by rw [mul_comm]))
  have hQQ : Q.comp Q = Q := by
    ext f x
    change f (P (P x)) = f (P x)
    have hx : P (P x) = P x := congrFun (congrArg DFunLike.coe hPP) x
    rw [hx]
  have hQrange : ¬ FiniteDimensional ℝ (LinearMap.range Q.toLinearMap) := by
    intro hfin
    let Pr : X →L[ℝ] LinearMap.range P.toLinearMap :=
      P.codRestrict (LinearMap.range P.toLinearMap) (fun x => ⟨x, rfl⟩)
    let ι : StrongDual ℝ (LinearMap.range P.toLinearMap) →ₗ[ℝ] LinearMap.range Q.toLinearMap :=
      { toFun := fun g => ⟨g.comp Pr, ⟨g.comp Pr, by
          ext x
          change g ⟨P (P x), _⟩ = g ⟨P x, _⟩
          congr 1
          ext
          exact congrFun (congrArg DFunLike.coe hPP) x⟩⟩
        map_add' := fun g₁ g₂ => by ext x; rfl
        map_smul' := fun c g => by ext x; rfl }
    have hinj : Function.Injective ι := by
      intro g₁ g₂ h
      ext ⟨y, x, rfl⟩
      exact congrFun (congrArg DFunLike.coe (congrArg Subtype.val h)) x
    have : IsNoetherian ℝ (LinearMap.range Q.toLinearMap) :=
      isNoetherian_of_isNoetherianRing_of_finite ℝ (LinearMap.range Q.toLinearMap)
    have hfinDual : FiniteDimensional ℝ (StrongDual ℝ (LinearMap.range P.toLinearMap)) :=
      Module.Finite.of_injective ι hinj
    exact not_finiteDimensional_strongDual hrange hfinDual
  have hQker : ¬ FiniteDimensional ℝ (LinearMap.ker Q.toLinearMap) := by
    intro hfin
    let Pk : X →L[ℝ] LinearMap.ker P.toLinearMap :=
      (ContinuousLinearMap.id ℝ X - P).codRestrict (LinearMap.ker P.toLinearMap) (fun x => by
        change P (x - P x) = 0
        rw [map_sub, show P (P x) = P x from congrFun (congrArg DFunLike.coe hPP) x, sub_self])
    let ι : StrongDual ℝ (LinearMap.ker P.toLinearMap) →ₗ[ℝ] LinearMap.ker Q.toLinearMap :=
      { toFun := fun g => ⟨g.comp Pk, by
          ext x
          change g ⟨P x - P (P x), _⟩ = 0
          have hx : P x - P (P x) = 0 := by
            rw [show P (P x) = P x from congrFun (congrArg DFunLike.coe hPP) x, sub_self]
          have h0 : (⟨P x - P (P x), by
              change P (P x - P (P x)) = 0
              rw [hx, map_zero]⟩ : LinearMap.ker P.toLinearMap) = 0 := Subtype.ext hx
          exact (congrArg g h0).trans (map_zero g)⟩
        map_add' := fun g₁ g₂ => by ext x; rfl
        map_smul' := fun c g => by ext x; rfl }
    have hinj : Function.Injective ι := by
      intro g₁ g₂ h
      ext ⟨y, hy⟩
      have h1 : g₁ (Pk y) = g₂ (Pk y) :=
        congrFun (congrArg DFunLike.coe (congrArg Subtype.val h)) y
      have hy0 : P y = 0 := hy
      have hsub : Pk y = ⟨y, hy⟩ := by
        ext; simp [Pk, hy0]
      rwa [hsub] at h1
    have : IsNoetherian ℝ (LinearMap.ker Q.toLinearMap) :=
      isNoetherian_of_isNoetherianRing_of_finite ℝ (LinearMap.ker Q.toLinearMap)
    have hfinDual : FiniteDimensional ℝ (StrongDual ℝ (LinearMap.ker P.toLinearMap)) :=
      Module.Finite.of_injective ι hinj
    exact not_finiteDimensional_strongDual hker hfinDual
  exact ⟨Q, hQQ, hQrange, hQker⟩

theorem OMA.solution : type_of% @OMA.S_mo_483253.main := by
  intro X _ _ hsurj
  constructor
  · exact decomposable_strongDual
  · intro hdual
    obtain ⟨P, hPP, hrange, hker⟩ := decomposable_strongDual hdual
    let e : X ≃L[ℝ] StrongDual ℝ (StrongDual ℝ X) :=
      (LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi ℝ (E := X)) hsurj).toContinuousLinearEquiv
    let P' : X →L[ℝ] X :=
      e.symm.toContinuousLinearMap.comp (P.comp e.toContinuousLinearMap)
    have hP'P' : P'.comp P' = P' := by
      ext x
      change e.symm (P (e (e.symm (P (e x))))) = e.symm (P (e x))
      rw [e.apply_symm_apply]
      exact congrArg e.symm (congrFun (congrArg DFunLike.coe hPP) (e x))
    have hP'range : ¬ FiniteDimensional ℝ (LinearMap.range P'.toLinearMap) := by
      intro hfin
      let ι : LinearMap.range P.toLinearMap →ₗ[ℝ] LinearMap.range P'.toLinearMap :=
        { toFun := fun y => ⟨e.symm y.1, by
            obtain ⟨z, hz⟩ := y.2
            refine ⟨e.symm z, ?_⟩
            change P z = y.1 at hz
            change e.symm (P (e (e.symm z))) = e.symm y.1
            rw [e.apply_symm_apply, hz]⟩
          map_add' := fun a b => by ext; exact map_add e.symm _ _
          map_smul' := fun c a => by ext; exact map_smul e.symm _ _ }
      have hinj : Function.Injective ι := fun a b h =>
        Subtype.ext (e.symm.injective (congrArg Subtype.val h))
      exact hrange (FiniteDimensional.of_injective ι hinj)
    have hP'ker : ¬ FiniteDimensional ℝ (LinearMap.ker P'.toLinearMap) := by
      intro hfin
      let ι : LinearMap.ker P.toLinearMap →ₗ[ℝ] LinearMap.ker P'.toLinearMap :=
        { toFun := fun y => ⟨e.symm y.1, by
            have hy : P y.1 = 0 := y.2
            change e.symm (P (e (e.symm y.1))) = 0
            rw [e.apply_symm_apply, hy, map_zero]⟩
          map_add' := fun a b => by ext; exact map_add e.symm _ _
          map_smul' := fun c a => by ext; exact map_smul e.symm _ _ }
      have hinj : Function.Injective ι := fun a b h =>
        Subtype.ext (e.symm.injective (congrArg Subtype.val h))
      exact hker (FiniteDimensional.of_injective ι hinj)
    exact ⟨P', hP'P', hP'range, hP'ker⟩
