import OMAStatements.S_mo_379129

open OMA.S_mo_379129
open CategoryTheory CategoryTheory.Bicategory Opposite

namespace OMA.P_mo_379129
universe u v w
variable {C : Type u} [Category.{v} C]
variable {F G : StackDiagram C}
variable {P : Cᵒᵖ ⥤ Type (max u v)}

lemma thin₂ {A : Type w} {X : Cat.{w,w}}
    {f g : X ⟶ Cat.of (Discrete A)} (a b : f ⟶ g) : a = b := by
  apply Cat.Hom₂.ext
  ext x
  exact @Subsingleton.elim _ (@Discrete.instSubsingletonDiscreteHom A (f.toFunctor.obj x) (g.toFunctor.obj x)) _ _

lemma disc_ext {A : Type w} {X : Cat.{w,w}}
    {f g : X ⟶ Cat.of (Discrete A)}
    (h : ∀ x, (f.toFunctor.obj x).as = (g.toFunctor.obj x).as) : f = g := by
  apply Cat.Hom.ext
  refine CategoryTheory.Functor.ext (fun x => Discrete.ext (h x)) ?_
  intro x y i
  exact @Subsingleton.elim _ (@Discrete.instSubsingletonDiscreteHom A (f.toFunctor.obj x) (f.toFunctor.obj y)) _ _

def toClasses (t : F.StrongTrans (discreteDiagram P)) : classes F ⟶ P where
  app U := ↾(Quotient.lift (fun x => ((t.app (.mk U)).toFunctor.obj x).as)
    (fun _ _ ⟨e⟩ => Discrete.eq_of_hom ((t.app (.mk U)).toFunctor.map e.hom)))
  naturality U V i := by
    apply ConcreteCategory.hom_ext
    intro q
    refine Quotient.inductionOn q (fun x => ?_)
    exact Discrete.eq_of_hom ((Cat.Hom.toNatIso (t.naturality i.toLoc)).hom.app x)

set_option maxHeartbeats 400000 in
def fromClasses [∀ U : Cᵒᵖ, IsGroupoid (Fiber F U)]
    (t : classes F ⟶ P) : F.StrongTrans (discreteDiagram P) where
  app U := Functor.toCatHom {
    obj := fun x => Discrete.mk (t.app U.as (Quotient.mk _ x))
    map := fun {x y} f => Discrete.eqToHom' (congrArg (t.app U.as) (Quotient.sound ⟨asIso f⟩))
    map_id := by intros; apply Subsingleton.elim
    map_comp := by intros; apply Subsingleton.elim }
  naturality i := eqToIso (by
    apply disc_ext
    intro x
    exact NatTrans.naturality_apply t i.as (Quotient.mk _ x))
  naturality_naturality := by intros; apply thin₂
  naturality_id := by intros; apply thin₂
  naturality_comp := by intros; apply thin₂

lemma to_from [∀ U : Cᵒᵖ, IsGroupoid (Fiber F U)] (t : classes F ⟶ P) :
    toClasses (fromClasses t) = t := by
  ext U q
  refine Quotient.inductionOn q (fun x => ?_)
  rfl

lemma to_inj : Function.Injective (toClasses (F := F) (P := P)) := by
  intro s t h
  have ha : s.app = t.app := by
    funext U
    apply disc_ext
    intro x
    exact congrArg (fun k : classes F ⟶ P => k.app U.as (Quotient.mk _ x)) h
  cases s
  cases t
  cases ha
  congr
  funext a b i
  apply Iso.ext
  apply thin₂

lemma to_comp (η : F.StrongTrans G) (t : G.StrongTrans (discreteDiagram P)) :
    toClasses (η.vcomp t) = classesMap η ≫ toClasses t := by
  ext U q
  refine Quotient.inductionOn q (fun x => ?_)
  rfl

lemma localW (J : GrothendieckTopology C) (η : F.StrongTrans G)
    (h : GerbeMorphism J η) : J.W (classesMap η) := by
  apply (J.W_iff_isLocallyBijective _).2
  constructor
  · constructor
    intro U a b
    refine Quotient.inductionOn₂ a b (fun x y hab => ?_)
    have he : Nonempty ((applyStackMap η U).obj x ≅ (applyStackMap η U).obj y) :=
      Quotient.exact hab
    obtain ⟨e⟩ := he
    obtain ⟨R, hR, hr⟩ := h.2 U.unop x y e
    apply J.superset_covering _ hR
    intro V i hi
    obtain ⟨a, _⟩ := hr i hi
    exact Quotient.sound ⟨a⟩
  · constructor
    intro U a
    refine Quotient.inductionOn a (fun y => ?_)
    obtain ⟨R, hR, hr⟩ := h.1 U y
    apply J.superset_covering _ hR
    intro V i hi
    obtain ⟨x, e⟩ := hr i hi
    exact ⟨Quotient.mk _ x, Quotient.sound e⟩

end OMA.P_mo_379129

open OMA.P_mo_379129

theorem OMA.solution : type_of% @OMA.S_mo_379129.main := by
  intro C _ J F G _ _ η h
  have H := localW J η h
  have hb (Z : Sheaf J (Type _)) :
      Function.Bijective (fun t : classes G ⟶ Z.obj => classesMap η ≫ t) :=
    H Z.obj Z.property
  refine ⟨?_, hb, ?_⟩
  · intro Z
    constructor
    · intro s t e
      apply to_inj
      apply (hb Z).1
      change classesMap η ≫ toClasses s = classesMap η ≫ toClasses t
      change η.vcomp s = η.vcomp t at e
      rw [← to_comp, ← to_comp, e]
    · intro s
      obtain ⟨t, ht⟩ := (hb Z).2 (toClasses s)
      refine ⟨fromClasses t, to_inj ?_⟩
      change classesMap η ≫ t = toClasses s at ht
      rw [to_comp, to_from, ht]
  · intro Y Z p hp
    simpa only [Function.comp_def, Category.assoc] using (hb Z).comp hp
