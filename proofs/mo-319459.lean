import OMAStatements.S_mo_319459
open CategoryTheory

-- Faithful contravariant functor Type^op to Type, X mapsto (X -> Prop); compose with F.op or G.rightOp.
def D : (Type _)ᵒᵖ ⥤ Type _ where
  obj X := X.unop → Prop
  map f := ↾(· ∘ f.unop)

instance : D.Faithful := ⟨fun {_ _ _ g} h => Quiver.Hom.unop_inj <| by ext x; exact (congrFun (ConcreteCategory.congr_hom h (· = g.unop x)) x).mpr rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_319459.main := fun _ _ =>
  ⟨fun ⟨F, _⟩ => ⟨F.op ⋙ D, inferInstance⟩, fun ⟨G, _⟩ => ⟨G.rightOp ⋙ D, inferInstance⟩⟩
