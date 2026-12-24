import OMAStatements.S_mo_321785
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers

open CategoryTheory Limits

theorem OMA.solution : type_of% @OMA.S_mo_321785.main := by
  constructor
  · intro R inst
    exact ⟨inferInstance, fun M N f => inferInstance⟩
  let M := ModuleCat.of ℤ ℤ
  let f : M ⟶ M := ModuleCat.ofHom ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))
  refine ⟨M, f, ?_⟩
  intro h
  let F := forget (ModuleCat.{0} ℤ)
  let q := coequalizer.π f 0
  have hq : q.hom (2 : ℤ) = 0 := by
    have e := congrArg (fun a : M ⟶ coequalizer f 0 => a.hom (1 : ℤ))
      (coequalizer.condition f 0)
    change q.hom ((2 : ℤ) * 1) = q.hom 0 at e
    simpa using e
  have eq : q.hom (3 : ℤ) = q.hom (1 : ℤ) := by
    rw [show (3 : ℤ) = 2 + 1 by decide, map_add, hq, zero_add]
  let k : F.obj M ⟶ (ℤ : Type) := TypeCat.ofHom fun x => if (x : ℤ) = 1 then 1 else 0
  have hk : F.map f ≫ k = F.map (0 : M ⟶ M) ≫ k := by
    ext x
    change ℤ at x
    change (if 2 * (x : ℤ) = 1 then (1 : ℤ) else 0) = (if (0 : ℤ) = 1 then 1 else 0)
    rw [if_neg (show 2 * x ≠ 1 by omega), if_neg (by decide)]
  let hc := isColimitCoforkMapOfIsColimit F (coequalizer.condition f 0)
    (coequalizerIsCoequalizer f 0)
  have he := Cofork.IsColimit.π_desc' hc k hk
  let d := Cofork.IsColimit.desc hc k hk
  have hd (x : ℤ) : d (q.hom x) = k x := ConcreteCategory.congr_hom he x
  have ne : k (3 : ℤ) ≠ k (1 : ℤ) := by decide
  exact ne ((hd 3).symm.trans ((congrArg d eq).trans (hd 1)))
