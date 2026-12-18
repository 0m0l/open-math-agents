import OMAStatements.S_mo_429599

namespace OMA.S_mo_429599

open CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj OMA.S_mo_429599

noncomputable section

local instance : typeToCat.{0}.IsRightAdjoint :=
  ⟨_, ⟨Cat.connectedComponentsTypeToCatAdj⟩⟩

local instance : typeToCat.{0}.Braided :=
  Functor.Braided.ofChosenFiniteProducts _

private abbrev Marker : CommGrp Cat.{0, 0} :=
  typeToCat.mapCommGrp.obj (CommGrpTypeEquivalenceCommGrp.inverse.obj (CommGrpCat.of H))

private def low : Discrete H := ⟨Multiplicative.ofAdd (0 : ZMod 2)⟩
private def high : Discrete H := ⟨Multiplicative.ofAdd (1 : ZMod 2)⟩

private theorem high_ne_low : high ≠ low := by
  intro h
  exact one_ne_zero (congrArg (fun x : Discrete H => Multiplicative.toAdd x.as) h)

private def mark : G × G ⥤ Discrete H where
  obj x := if x.1.1.as && x.2.1.as then high else low
  map {x y} f := Discrete.eqToHom (by
    rw [Discrete.eq_of_hom f.1.1, Discrete.eq_of_hom f.2.1])
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private abbrev Point := Cat.of (Discrete PUnit)

private def pointHom {C : Cat.{0, 0}} (x : C) : Point ⟶ C :=
  ((Functor.const (Discrete PUnit)).obj x).toCatHom

private def atPoint {C : Cat.{0, 0}} (f : Point ⟶ C) : C :=
  f.toFunctor.obj ⟨PUnit.unit⟩

private theorem atPoint_injective {C : Cat.{0, 0}} :
    Function.Injective (atPoint (C := C)) := by
  intro f g h
  apply Cat.Hom.ext
  have isUnit (x : Discrete PUnit) : x = ⟨PUnit.unit⟩ := by
    rcases x with ⟨⟨⟩⟩
    rfl
  have hfg (x : Discrete PUnit) : f.toFunctor.obj x = g.toFunctor.obj x := by
    rw [isUnit x]
    exact h
  refine Functor.hext hfg ?_
  intro x y a
  have hxy : y = x := (isUnit y).trans (isUnit x).symm
  subst y
  have ha : a = 𝟙 x := @Subsingleton.elim
    (x ⟶ x) (Discrete.instSubsingletonDiscreteHom _ _) _ _
  rw [ha]
  have hid := (eqToHom_heq_id_dom _ _ (hfg x)).symm.trans (eqToHom_heq_id_cod _ _ (hfg x))
  exact (heq_of_eq (f.toFunctor.map_id x)).trans
    (hid.trans (heq_of_eq (g.toFunctor.map_id x)).symm)

private def post {A B : CommGrp Cat.{0, 0}} (f : A ⟶ B) :
    (Point ⟶ A.X) →* (Point ⟶ B.X) :=
  IsMonHom.monoidHom f.hom.hom.hom Point

private def pre {C D : Cat.{0, 0}} (A : CommGrp Cat.{0, 0}) (f : C ⟶ D) :
    (D ⟶ A.X) →* (C ⟶ A.X) where
  toFun g := f ≫ g
  map_one' := by simp [Hom.one_def]
  map_mul' g h := by
    simp only [Hom.mul_def, ← Category.assoc, CartesianMonoidalCategory.comp_lift]

private def word {M : Type} [Group M] (a b c d : M) : M := (a * d) * (b * c)⁻¹

private theorem map_word {M N : Type} [Group M] [Group N] (f : M →* N)
    (a b c d : M) : f (word a b c d) = word (f a) (f b) (f c) (f d) := by
  simp [word]

private theorem word_rows {M : Type} [Group M] (a b : M) : word a a b b = 1 := by
  simp [word]

private theorem word_columns {M : Type} [CommGroup M] (a b : M) : word a b a b = 1 := by
  rw [word, mul_comm b a, mul_inv_cancel]

private def generator {A : CommGrp Cat.{0, 0}} (η₂ : G × G ⥤ A.X) (x y : Bool) :
    Point ⟶ A.X := pointHom (η₂.obj (point x, point y))

private def witness {A : CommGrp Cat.{0, 0}} (η₂ : G × G ⥤ A.X) : Point ⟶ A.X :=
  word (generator η₂ false false) (generator η₂ false true)
    (generator η₂ true false) (generator η₂ true true)

private theorem witness_has_no_arrow {A : CommGrp Cat.{0, 0}} (η₂ : G × G ⥤ A.X)
    (m : A ⟶ Marker) (hm : η₂ ⋙ (U.map m).toFunctor ≅ mark) :
    IsEmpty (atPoint (witness η₂) ⟶ atPoint (1 : Point ⟶ A.X)) := by
  have identify (x y : Bool) : post m (generator η₂ x y) =
      pointHom (if x && y then high else low : Marker.X) := by
    apply atPoint_injective
    exact Discrete.ext (Discrete.eq_of_hom (hm.hom.app (point x, point y)))
  constructor
  intro f
  have hw : post m (witness η₂) = 1 := by
    rw [← map_one (post m)]
    apply atPoint_injective
    exact Discrete.ext (Discrete.eq_of_hom ((U.map m).toFunctor.map f))
  rw [witness, map_word, identify, identify, identify, identify] at hw
  simp only [Bool.false_and, Bool.true_and, word] at hw
  exact high_ne_low (congrArg atPoint (mul_left_cancel (mul_inv_eq_one.mp hw)))

private abbrev Interval := Cat.of WalkingParallelPair

private theorem projected_arrow {A B : CommGrp Cat.{0, 0}}
    (p : A ⟶ B) (η₂ : G × G ⥤ A.X) (s : Bool → Bool → B.X)
    (hm : ∀ x y, (U.map p).toFunctor.obj (η₂.obj (point x, point y)) ⟶ s x y)
    (hs : word (pointHom (s false false)) (pointHom (s false true))
      (pointHom (s true false)) (pointHom (s true true)) = 1) :
    Nonempty ((U.map p).toFunctor.obj (atPoint (witness η₂)) ⟶
      (U.map p).toFunctor.obj (atPoint (1 : Point ⟶ A.X))) := by
  let segment (x y : Bool) : Interval ⟶ B.X := (parallelPair (hm x y) (hm x y)).toCatHom
  let path := word (segment false false) (segment false true) (segment true false) (segment true true)
  have start (x y : Bool) :
      pre B (pointHom WalkingParallelPair.zero) (segment x y) = post p (generator η₂ x y) :=
    atPoint_injective rfl
  have finish (x y : Bool) :
      pre B (pointHom WalkingParallelPair.one) (segment x y) = pointHom (s x y) :=
    atPoint_injective rfl
  have h₀ : pre B (pointHom WalkingParallelPair.zero) path = post p (witness η₂) := by
    simp only [path, map_word, witness, start]
  have h₁ : pre B (pointHom WalkingParallelPair.one) path = (1 : Point ⟶ B.X) := by
    simpa only [path, map_word, finish] using hs
  refine ⟨?_⟩
  have f := path.toFunctor.map WalkingParallelPairHom.left
  change atPoint (pre B (pointHom WalkingParallelPair.zero) path) ⟶
    atPoint (pre B (pointHom WalkingParallelPair.one) path) at f
  rw [h₀, h₁, ← map_one (post p)] at f
  exact f

private theorem nontrivial_vertex_groups (x : G) : ∃ f : x ⟶ x, f ≠ 𝟙 x := by
  refine ⟨(𝟙 x.1, Multiplicative.ofAdd (1 : ZMod 2)), ?_⟩
  intro h
  have he : (Multiplicative.ofAdd (1 : ZMod 2) : H) = 1 := congrArg Prod.snd h
  exact (by decide : (Multiplicative.ofAdd (1 : ZMod 2) : H) ≠ 1) he

end

end OMA.S_mo_429599

open scoped CategoryTheory.MonObj OMA.S_mo_429599

open OMA.S_mo_429599 in
theorem OMA.solution : type_of% @OMA.S_mo_429599.main := by
  refine ⟨nontrivial_vertex_groups, fun _ _ => rfl, ?_⟩
  rintro A B p q unitProduct unit hfree ⟨hleft⟩ ⟨hright⟩ hfull
  let _ := hfull
  obtain ⟨m, ⟨hm⟩⟩ := hfree Marker mark
  obtain ⟨l⟩ := projected_arrow p unitProduct (fun x _ => unit.obj (point x))
    (fun x y => hleft.hom.app (point x, point y)) (word_rows _ _)
  obtain ⟨r⟩ := projected_arrow q unitProduct (fun _ y => unit.obj (point y))
    (fun x y => hright.hom.app (point x, point y)) (word_columns _ _)
  obtain ⟨f, _⟩ := (comparison p q).map_surjective (l, r)
  exact (witness_has_no_arrow unitProduct m hm).false f
