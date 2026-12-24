import OMAStatements.S_mo_428676

-- Credit: @pankajarm

open OMA.S_mo_428676
open CategoryTheory

namespace OMA.P_mo_428676

variable {G X : Type} [Group G] [MulAction G X]

def stabilizerAut (x : X) (g : MulAction.stabilizer G x) :
    Aut (ActionGroupoid.mk (G := G) x) where
  hom := ⟨g.val, g.property⟩
  inv := ⟨g.val⁻¹, by
    have hx : g.val • x = x := g.property
    calc
      g.val⁻¹ • x = g.val⁻¹ • (g.val • x) := congrArg (fun y => g.val⁻¹ • y) hx.symm
      _ = x := by rw [← mul_smul, inv_mul_cancel, one_smul]⟩
  hom_inv_id := Subtype.ext (inv_mul_cancel g.val)
  inv_hom_id := Subtype.ext (mul_inv_cancel g.val)

def autEquiv (x : X) :
    Aut (ActionGroupoid.mk (G := G) x) ≃* MulAction.stabilizer G x where
  toFun f := f.hom
  invFun := stabilizerAut x
  left_inv f := Aut.ext rfl
  right_inv g := rfl
  map_mul' f g := rfl

def orbitClass (x : ActionGroupoid G X) : MulAction.orbitRel.Quotient G X :=
  Quotient.mk (MulAction.orbitRel G X) x.obj

def toOrbits : ActionGroupoid G X ⥤ Discrete (MulAction.orbitRel.Quotient G X) where
  obj x := Discrete.mk (orbitClass x)
  map {x y} f := Discrete.eqToHom' (Quotient.sound
    (show MulAction.orbitRel G X y.obj x.obj from ⟨f.val, f.property⟩)).symm
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

end OMA.P_mo_428676

open OMA.P_mo_428676

theorem OMA.solution : type_of% @OMA.S_mo_428676.main := by
  intro G X _ _
  refine ⟨fun x => ⟨autEquiv x⟩, ⟨?_, ?_⟩, ?_⟩
  · intro h g x hg
    let a : MulAction.stabilizer G x := ⟨g, hg⟩
    have he := (h x).elim ((autEquiv x).symm a) ((autEquiv x).symm 1)
    exact congrArg Subtype.val ((autEquiv x).symm.injective he)
  · intro h x
    refine ⟨fun f k => (autEquiv x).injective ?_⟩
    apply Subtype.ext
    exact (h _ x ((autEquiv x) f).property).trans
      (h _ x ((autEquiv x) k).property).symm
  · intro h
    let F : ActionGroupoid G X ⥤ Discrete (MulAction.orbitRel.Quotient G X) := toOrbits
    letI : F.IsEquivalence := {
      faithful := ⟨by
        intro x y f k _
        change (f : {g : G // g • x.obj = y.obj}) = k
        apply Subtype.ext
        have hk : k.val • x.obj = y.obj := k.property
        have hf : f.val • x.obj = y.obj := f.property
        have hs : (k.val⁻¹ * f.val) • x.obj = x.obj := by
          calc
            (k.val⁻¹ * f.val) • x.obj = k.val⁻¹ • (f.val • x.obj) := mul_smul _ _ _
            _ = k.val⁻¹ • (k.val • x.obj) := congrArg (fun z => k.val⁻¹ • z) (hf.trans hk.symm)
            _ = x.obj := by rw [← mul_smul, inv_mul_cancel, one_smul]
        have he := congrArg (fun g : G => k.val * g) (h _ _ hs)
        simpa only [← mul_assoc, mul_inv_cancel, one_mul, mul_one] using he⟩
      full := ⟨by
        intro x y f
        have he : orbitClass y = orbitClass x := (Discrete.eq_of_hom f).symm
        have hr : MulAction.orbitRel G X y.obj x.obj := Quotient.exact he
        obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp hr
        exact ⟨⟨g, hg⟩, Subsingleton.elim _ _⟩⟩
      essSurj := Functor.essSurj_of_surj (by
        rintro ⟨q⟩
        refine Quotient.inductionOn q ?_
        intro x
        exact ⟨⟨x⟩, rfl⟩) }
    exact ⟨F.asEquivalence⟩
