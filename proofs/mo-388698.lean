import OMAStatements.S_mo_388698
import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_388698

universe u

theorem mo388698_fst {S X : Scheme.{u}} (π : X ⟶ S) {G : Type u} (g : G) :
    component π g ≫ pullback.fst π (structureMap S G) = 𝟙 X :=
  pullback.lift_fst _ _ _

theorem mo388698_snd {S X : Scheme.{u}} (π : X ⟶ S) {G : Type u} (g : G) :
    component π g ≫ pullback.snd π (structureMap S G) = π ≫ Sigma.ι (fun _ : G => S) g :=
  pullback.lift_snd _ _ _

theorem mo388698_colim {S X : Scheme.{u}} (π : X ⟶ S) (G : Type u) [Finite G] :
    Nonempty (IsColimit (Cofan.mk (pullback π (structureMap S G))
      (fun g : G => component π g))) := by
  have hc : IsColimit (Cofan.mk _ (Sigma.ι (fun _ : G => S))) := coproductIsCoproduct _
  have huniv := (FinitaryExtensive.isVanKampen_finiteCoproducts hc).isUniversal
  refine huniv (Cofan.mk (pullback π (structureMap S G)) (fun g : G => component π g))
    (Discrete.natTrans fun _ => π) (pullback.snd π (structureMap S G)) ?_ (.of_discrete _) ?_
  · ext ⟨g⟩
    exact (mo388698_snd π g).symm
  · rintro ⟨g⟩
    have e1 : component π g ≫ pullback.fst π (structureMap S G) = 𝟙 X := mo388698_fst π g
    have e2 : Sigma.ι (fun _ : G => S) g ≫ structureMap S G = 𝟙 S := by simp [structureMap]
    have s : IsPullback (component π g ≫ pullback.fst π (structureMap S G)) π π
        (Sigma.ι (fun _ : G => S) g ≫ structureMap S G) := by
      rw [e1, e2]
      exact IsPullback.of_horiz_isIso ⟨by simp⟩
    exact IsPullback.of_right s (mo388698_snd π g)
      (IsPullback.of_hasPullback π (structureMap S G))

theorem OMA.solution : type_of% @OMA.S_mo_388698.main := by
  intro S X π G _ _
  obtain ⟨hc⟩ := mo388698_colim π G
  have fac : ∀ (f : G → (X ⟶ X)) (g : G),
      component π g ≫ Cofan.IsColimit.desc hc f = f g :=
    fun f g => Cofan.IsColimit.fac hc f g
  have hext : ∀ {Y : Scheme} (a b : pullback π (structureMap S G) ⟶ Y),
      (∀ g : G, component π g ≫ a = component π g ≫ b) → a = b :=
    fun a b h => Cofan.IsColimit.hom_ext hc a b h
  have hfst : ∀ g : G, component π g ≫ pullback.fst π (structureMap S G) = 𝟙 X :=
    fun g => mo388698_fst π g
  have hw : ∀ (a : SchemeAction π G) (g : G), (component π g ≫ a.val) ≫ π = π := by
    intro a g
    rw [Category.assoc, a.property.1, ← Category.assoc, hfst, Category.id_comp]
  have hk : ∀ (a : SchemeAction π G) (g h : G),
      (component π h ≫ a.val) ≫ (component π g ≫ a.val) = component π (g * h) ≫ a.val :=
    fun a g h => (a.property.2.2 g h).symm
  refine ⟨
    { toFun := fun ρ =>
        Subtype.mk (Cofan.IsColimit.desc hc (fun g => (ρ g).hom.left)) ⟨?_, ?_, ?_⟩
      invFun := fun a =>
        { toFun := fun g =>
            (Iso.mk (Over.homMk (component π g ≫ a.val) (hw a g))
              (Over.homMk (component π g⁻¹ ≫ a.val) (hw a g⁻¹)) ?_ ?_ :
              Over.mk π ≅ Over.mk π)
          map_one' := ?_
          map_mul' := ?_ }
      left_inv := ?_
      right_inv := ?_ }, ?_⟩
  · apply hext
    intro g
    rw [← Category.assoc, fac, ← Category.assoc, hfst, Category.id_comp]
    exact Over.w (ρ g).hom
  · refine (fac _ 1).trans ?_
    show (ρ 1).hom.left = 𝟙 X
    rw [map_one]
    rfl
  · intro g h
    rw [fac, fac, fac, map_mul]
    rfl
  · apply Over.OverMorphism.ext
    show (component π g ≫ a.val) ≫ (component π g⁻¹ ≫ a.val) = 𝟙 X
    rw [hk, inv_mul_cancel]
    exact a.property.2.1
  · apply Over.OverMorphism.ext
    show (component π g⁻¹ ≫ a.val) ≫ (component π g ≫ a.val) = 𝟙 X
    rw [hk, mul_inv_cancel]
    exact a.property.2.1
  · apply Aut.ext
    apply Over.OverMorphism.ext
    exact a.property.2.1
  · intro g h
    apply Aut.ext
    apply Over.OverMorphism.ext
    exact a.property.2.2 g h
  · intro ρ
    apply MonoidHom.ext
    intro g
    apply Aut.ext
    apply Over.OverMorphism.ext
    exact fac _ g
  · intro a
    apply Subtype.ext
    apply hext
    intro g
    exact fac _ g
  · intro ρ g
    exact fac _ g
