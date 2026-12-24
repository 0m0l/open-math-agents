import OMAStatements.S_mo_438419

open OMA.S_mo_438419
open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial

universe u

namespace OMA.P_mo_438419

lemma missingFace (p : Δ[0] ⟶ pullback (SSet.horn.{u} 1 0).ι (stdSimplex.δ (0 : Fin 2))) :
    False := by
  let H := SSet.horn.{u} 1 0
  let d : Δ[0] ⟶ Δ[1] := stdSimplex.δ (0 : Fin 2)
  have hs : p ≫ pullback.snd H.ι d = 𝟙 Δ[0] := stdSimplex.ext₀
  have he : (p ≫ pullback.fst H.ι d) ≫ H.ι = d := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hs, Category.id_comp]
  have hr : Subcomplex.range d ≤ H := calc
    Subcomplex.range d = Subcomplex.range ((p ≫ pullback.fst H.ι d) ≫ H.ι) :=
      congrArg Subcomplex.range he.symm
    _ ≤ Subcomplex.range H.ι := Subfunctor.range_comp_le _ _
    _ = H := Subfunctor.range_ι _
  change Subcomplex.range (stdSimplex.δ (0 : Fin 2)) ≤ SSet.horn 1 0 at hr
  rw [stdSimplex.range_δ] at hr
  exact (SSet.subcomplex_le_horn_iff _ _).mp hr le_rfl

lemma fails (h : ∀ (X M : SSet.{u}) (φ : M ⟶ X) {A B : Over X} (f : A ⟶ B),
    SSet.anodyneExtensions f.left → SSet.anodyneExtensions ((Over.pullback φ).map f).left) :
    False := by
  let X : SSet.{u} := Δ[1]
  let M : SSet.{u} := Δ[0]
  let d : M ⟶ X := stdSimplex.δ (0 : Fin 2)
  let H := SSet.horn.{u} 1 (0 : Fin 2)
  let A : Over X := Over.mk H.ι
  let B : Over X := Over.mk (𝟙 X)
  let f : A ⟶ B := Over.homMk H.ι (Category.comp_id _)
  let g := ((Over.pullback d).map f).left
  have ha : SSet.anodyneExtensions g :=
    h X M d f (SSet.anodyneExtensions.horn_ι (n := 1) 0)
  rw [SSet.anodyneExtensions_eq_llp_rlp] at ha
  have hg : SSet.modelCategoryQuillen.J.rlp g := by
    intro U V j hj
    simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hj
    obtain ⟨n, ⟨i⟩⟩ := hj
    apply HasLiftingProperty.mk
    intro t b sq
    obtain ⟨k, hk⟩ : ∃ k : Fin (n + 2), k ≠ i := exists_ne i
    let vertex : (Δ[0] : SSet.{u}) ⟶ Δ[n] := SSet.yonedaEquiv.symm (stdSimplex.const n 0 _)
    exact (OMA.P_mo_438419.missingFace (vertex ≫ SSet.horn.ι i k hk ≫ t)).elim
  letI : HasLiftingProperty g g := ha g hg
  have sq : CommSq (𝟙 _) g g (𝟙 _) := ⟨by simp⟩
  let point : M ⟶ ((Over.pullback d).obj B).left :=
    pullback.lift d (𝟙 M) (by simp [B])
  exact OMA.P_mo_438419.missingFace (point ≫ sq.lift)

end OMA.P_mo_438419

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_438419.main) :=
  OMA.P_mo_438419.fails
