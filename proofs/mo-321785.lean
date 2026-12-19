import OMAStatements.S_mo_321785
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Abelian

open CategoryTheory Limits

theorem OMA.solution : type_of% @OMA.S_mo_321785.main := by
  constructor
  · intro R _
    exact ⟨inferInstance, fun M N f => inferInstance⟩
  · let M : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
    let f : M ⟶ M := (2 : ℤ) • 𝟙 M
    refine ⟨M, f, ?_⟩
    intro hpres
    have hc : IsColimit ((forget (ModuleCat.{0} ℤ)).mapCocone (colimit.cocone (parallelPair f 0))) :=
      isColimitOfPreserves (forget (ModuleCat.{0} ℤ)) (colimit.isColimit (parallelPair f 0))
    let gFun : ℤ → ℤ := fun n => if n % 2 = 0 then 0 else n
    let g : (forget (ModuleCat.{0} ℤ)).obj M ⟶ ℤ := TypeCat.ofHom gFun
    have hg : (forget (ModuleCat.{0} ℤ)).map f ≫ g =
        (forget (ModuleCat.{0} ℤ)).map (0 : M ⟶ M) ≫ g := by
      ext n
      change gFun (2 * n) = gFun 0
      have hmod : (2 * n) % 2 = 0 := Int.mul_emod_right 2 n
      simp [gFun, hmod]
    let h : (forget (ModuleCat.{0} ℤ)).obj (cokernel f) ⟶ ℤ :=
      hc.desc (Cocone.mk ℤ {
        app := fun j => match j with
          | WalkingParallelPair.zero => (forget (ModuleCat.{0} ℤ)).map f ≫ g
          | WalkingParallelPair.one => g
        naturality := by
          intro j k u
          cases u with
          | id _ => cases j <;> rfl
          | left => simp
          | right => simp [hg]
      })
    have hfac : (forget (ModuleCat.{0} ℤ)).map (cokernel.π f) ≫ h = g :=
      hc.fac _ WalkingParallelPair.one
    have hπ13 : (cokernel.π f) (3 : ℤ) = (cokernel.π f) (1 : ℤ) := by
      have hcond : (cokernel.π f) (f (1 : ℤ)) = 0 := by
        have := congrArg (fun φ : M ⟶ cokernel f => φ (1 : ℤ)) (cokernel.condition f)
        simpa using this
      have hf1 : f (1 : ℤ) = (2 : ℤ) := by
        change (2 : ℤ) • (1 : ℤ) = 2
        rfl
      rw [hf1] at hcond
      have h3 : (3 : ℤ) = 1 + 2 := by omega
      rw [h3, map_add, hcond, add_zero]
    have h1 : gFun 1 = h ((cokernel.π f) (1 : ℤ)) :=
      (congrArg (fun φ : (forget (ModuleCat.{0} ℤ)).obj M ⟶ ℤ => φ (1 : ℤ)) hfac).symm
    have h3 : gFun 3 = h ((cokernel.π f) (3 : ℤ)) :=
      (congrArg (fun φ : (forget (ModuleCat.{0} ℤ)).obj M ⟶ ℤ => φ (3 : ℤ)) hfac).symm
    rw [hπ13] at h3
    have h13 : gFun 1 = gFun 3 := h1.trans h3.symm
    simp [gFun] at h13
