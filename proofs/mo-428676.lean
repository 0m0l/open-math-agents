import OMAStatements.S_mo_428676
import Mathlib
-- Credit: @pankajarm
open CategoryTheory OMA.S_mo_428676

theorem x214w8_homext {G X : Type} [Group G] [MulAction G X] {x y : ActionGroupoid G X}
    (f g : x ⟶ y) (h : (f : {g : G // g • x.obj = y.obj}).1 = (g : {g : G // g • x.obj = y.obj}).1) :
    f = g := Subtype.ext h

def x214w8_toAut {G X : Type} [Group G] [MulAction G X] (x : X)
    (s : MulAction.stabilizer G x) : Aut (ActionGroupoid.mk (G := G) x) where
  hom := (⟨s.1, s.2⟩ : {g : G // g • x = x})
  inv := (⟨s.1⁻¹, by rw [inv_smul_eq_iff]; exact s.2.symm⟩ : {g : G // g • x = x})
  hom_inv_id := Subtype.ext (inv_mul_cancel s.1)
  inv_hom_id := Subtype.ext (mul_inv_cancel s.1)

def x214w8_autEquiv {G X : Type} [Group G] [MulAction G X] (x : X) :
    Aut (ActionGroupoid.mk (G := G) x) ≃* MulAction.stabilizer G x where
  toFun φ := ⟨(φ.hom : {g : G // g • x = x}).1, (φ.hom : {g : G // g • x = x}).2⟩
  invFun s := x214w8_toAut x s
  left_inv φ := by
    apply Aut.ext
    rfl
  right_inv s := rfl
  map_mul' φ ψ := rfl

theorem x214w8_free {G X : Type} [Group G] [MulAction G X]
    (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) (x y : ActionGroupoid G X)
    (f g : x ⟶ y) : f = g := by
  apply x214w8_homext
  have hf := (f : {g : G // g • x.obj = y.obj}).2
  have hg := (g : {g : G // g • x.obj = y.obj}).2
  have := hfree ((g : {g : G // g • x.obj = y.obj}).1⁻¹ * (f : {g : G // g • x.obj = y.obj}).1)
    x.obj (by rw [mul_smul, hf]; exact inv_smul_eq_iff.mpr hg.symm)
  rw [inv_mul_eq_one] at this
  exact this.symm

def x214w8_F (G X : Type) [Group G] [MulAction G X] :
    ActionGroupoid G X ⥤ Discrete (MulAction.orbitRel.Quotient G X) where
  obj x := ⟨Quotient.mk (MulAction.orbitRel G X) x.obj⟩
  map {x y} f := Discrete.eqToHom (by
    show Quotient.mk (MulAction.orbitRel G X) x.obj = Quotient.mk (MulAction.orbitRel G X) y.obj
    apply Quotient.sound
    refine MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ?_)
    exact ⟨(f : {g : G // g • x.obj = y.obj}).1⁻¹, by
      exact inv_smul_eq_iff.mpr (f : {g : G // g • x.obj = y.obj}).2.symm⟩)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

theorem OMA.solution : type_of% @OMA.S_mo_428676.main := by
  intro G X _ _
  refine ⟨fun x => ⟨x214w8_autEquiv x⟩, ?_, ?_⟩
  · constructor
    · intro h g x hg
      have := Subsingleton.elim (x214w8_toAut (G := G) x ⟨g, hg⟩) 1
      exact congrArg (fun φ : Aut (ActionGroupoid.mk (G := G) x) =>
        (φ.hom : {g : G // g • x = x}).1) this
    · intro hfree x
      constructor
      intro φ ψ
      apply Aut.ext
      exact x214w8_free hfree _ _ _ _
  · intro hfree
    let F := x214w8_F G X
    have hfull : F.Full := by
      constructor
      intro x y f
      have h := Discrete.eq_of_hom f
      have h' : Quotient.mk (MulAction.orbitRel G X) x.obj =
          Quotient.mk (MulAction.orbitRel G X) y.obj := h
      have h2 := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact h'))
      obtain ⟨g, hg⟩ := h2
      refine ⟨(⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩ : {g : G // g • x.obj = y.obj}), ?_⟩
      exact Subsingleton.elim _ _
    have hfaith : F.Faithful := ⟨fun {_ _} f g _ => x214w8_free hfree _ _ f g⟩
    have hess : F.EssSurj := by
      constructor
      intro d
      refine ⟨⟨d.as.out⟩, ⟨Discrete.eqToIso ?_⟩⟩
      show Quotient.mk (MulAction.orbitRel G X) d.as.out = d.as
      exact Quotient.out_eq d.as
    have : F.IsEquivalence := ⟨hfaith, hfull, hess⟩
    exact ⟨F.asEquivalence⟩
