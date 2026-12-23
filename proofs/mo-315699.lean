import OMAStatements.S_mo_315699

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MorphismProperty
open OMA.S_mo_315699

namespace OMA.P_mo_315699

abbrev C := Under (Bool : Type)

abbrev O : C := Under.mk (𝟙 (Bool : Type))

noncomputable def hO : IsInitial O := Under.mkIdInitial

abbrev B : C := Under.mk (TypeCat.ofHom (some : Bool → Option Bool))

abbrev Y : C := Under.mk (TypeCat.ofHom (fun _ : Bool => () : Bool → Unit))

noncomputable def gen : MorphismProperty C :=
  MorphismProperty.ofHoms (fun _ : Unit => hO.to B)

lemma initial_preserves {J : Type} [Category J] (j₀ : J)
    (arrows : ∀ j : J, j₀ ⟶ j) (K : J ⥤ C) :
    PreservesColimit K (coyoneda.obj (Opposite.op O)) := by
  refine ⟨fun {c} _ => ⟨{
    desc := fun s => TypeCat.ofHom (fun _ => s.ι.app j₀ (hO.to (K.obj j₀)))
    fac := ?_
    uniq := ?_ }⟩⟩
  · intro s j
    apply ConcreteCategory.hom_ext
    intro x
    have h := ConcreteCategory.congr_hom (s.w (arrows j)) (hO.to (K.obj j₀))
    change s.ι.app j (hO.to (K.obj j₀) ≫ K.map (arrows j)) =
      s.ι.app j₀ (hO.to (K.obj j₀)) at h
    change s.ι.app j₀ (hO.to (K.obj j₀)) = s.ι.app j x
    rw [hO.hom_ext x (hO.to (K.obj j₀) ≫ K.map (arrows j))]
    exact h.symm
  · intro s m hm
    apply ConcreteCategory.hom_ext
    intro x
    have h := ConcreteCategory.congr_hom (hm j₀) (hO.to (K.obj j₀))
    change m (hO.to (K.obj j₀) ≫ c.ι.app j₀) =
      s.ι.app j₀ (hO.to (K.obj j₀)) at h
    change m x = s.ι.app j₀ (hO.to (K.obj j₀))
    rw [hO.hom_ext x (hO.to (K.obj j₀) ≫ c.ι.app j₀)]
    exact h

local instance : HasSmallObjectArgument.{0} gen := by
  letI := Cardinal.fact_isRegular_aleph0.{0}
  letI := Cardinal.orderBotAleph0OrdToType.{0}
  letI : IsSmall.{0} gen := isSmall_ofHoms _
  refine ⟨Cardinal.aleph0, inferInstance, inferInstance, ?_⟩
  refine { preservesColimit := ?_ }
  intro A B X Y i hi f hf
  obtain ⟨j⟩ := hi
  exact initial_preserves ⊥ (fun j => homOfLE (bot_le : ⊥ ≤ j)) hf.F

local instance : CategoryWithCofibrations C := ⟨gen.rlp.llp⟩
local instance : CategoryWithFibrations C := ⟨gen.rlp⟩
local instance : CategoryWithWeakEquivalences C := ⟨⊤⟩

lemma trivialCof : trivialCofibrations C = gen.rlp.llp := by
  change gen.rlp.llp ⊓ ⊤ = _
  exact inf_top_eq _

lemma trivialFib : trivialFibrations C = gen.rlp := by
  change gen.rlp ⊓ ⊤ = _
  exact inf_top_eq _

local instance generatedWFS : IsWeakFactorizationSystem gen.rlp.llp gen.rlp where
  rlp := gen.rlp_llp_rlp
  llp := rfl

noncomputable local instance : ModelCategory C := by
  haveI : (weakEquivalences C).HasTwoOutOfThreeProperty :=
    inferInstanceAs ((⊤ : MorphismProperty C).HasTwoOutOfThreeProperty)
  haveI : IsWeakFactorizationSystem (cofibrations C) (trivialFibrations C) := by
    rw [trivialFib]
    exact generatedWFS
  haveI : IsWeakFactorizationSystem (trivialCofibrations C) (fibrations C) := by
    rw [trivialCof]
    exact generatedWFS
  exact ModelCategory.mk' C

lemma generated : CofibrantlyGenerated C :=
  ⟨gen, gen, inferInstance, inferInstance, trivialFib.symm, rfl⟩

def collapse (b : Bool) : B ⟶ O :=
  Under.homMk (TypeCat.ofHom (fun x => x.getD b)) (by
    apply ConcreteCategory.hom_ext
    intro x
    rfl)

lemma collapse_ne : collapse false ≠ collapse true := by
  intro h
  have e := congr_arg (fun f : B ⟶ O => f.right (none : Option Bool)) h
  change false = true at e
  cases e

lemma maps_equal : collapse false ≫ hO.to Y = collapse true ≫ hO.to Y := by
  apply Under.UnderMorphism.ext
  apply ConcreteCategory.hom_ext
  intro x
  exact Subsingleton.elim (α := Unit) _ _

lemma gen_lifts_of_surjective {X Z : C} (p : X ⟶ Z)
    (hp : Function.Surjective p.right) : gen.rlp p := by
  apply (rlp_ofHoms_iff_hasLiftingProperty Unit (hO.to B) p).2
  constructor
  intro f g sq
  obtain ⟨x, hx⟩ := hp (g.right (none : Option Bool))
  let d : B ⟶ X := Under.homMk
    (TypeCat.ofHom (fun z : Option Bool => z.elim x X.hom)) (by
      apply ConcreteCategory.hom_ext
      intro b
      rfl)
  refine ⟨⟨⟨d, hO.hom_ext _ _, ?_⟩⟩⟩
  apply Under.UnderMorphism.ext
  apply ConcreteCategory.hom_ext
  intro z
  change p.right (z.elim x X.hom) = g.right z
  cases z with
  | none => exact hx
  | some b =>
    have hx' := ConcreteCategory.congr_hom (Under.w p) b
    have hg' := ConcreteCategory.congr_hom (Under.w g) b
    exact hx'.trans hg'.symm

lemma initial_to_Y_rlp : gen.rlp (hO.to Y) := by
  apply gen_lifts_of_surjective
  intro x
  change Unit at x
  exact ⟨false, Subsingleton.elim (α := Unit) _ _⟩

lemma obstruction
    (D : FunctorialFactorizationData (cofibrations C) (trivialFibrations C))
    (h : ∀ X : C, (initialArrows hO ⋙ D.Z).map (hO.to X) =
      D.p.app ((initialArrows hO).obj O) ≫ D.i.app ((initialArrows hO).obj X)) :
    False := by
  let Q := initialArrows hO ⋙ D.Z
  let q : Q ⟶ 𝟭 C :=
    { app := fun X => D.p.app ((initialArrows hO).obj X)
      naturality := fun X Z f => D.p.naturality ((initialArrows hO).map f) }
  let iY : O ⟶ Q.obj Y := D.i.app ((initialArrows hO).obj Y)
  have hp : gen.rlp (q.app B) := by
    rw [← trivialFib]
    exact D.hp _
  have hs := (rlp_ofHoms_iff_hasLiftingProperty Unit (hO.to B) (q.app B)).1 hp
  let sq : CommSq (hO.to (Q.obj B)) (hO.to B) (q.app B) (𝟙 B) :=
    ⟨hO.hom_ext _ _⟩
  let s := sq.lift
  have hs' : s ≫ q.app B = 𝟙 B := sq.fac_right
  let sqY : CommSq (𝟙 O) iY (hO.to Y) (q.app Y) :=
    ⟨by
      rw [Category.id_comp]
      exact (D.fac_app (f := (initialArrows hO).obj Y)).symm⟩
  have hi : gen.rlp.llp iY := D.hi _
  have hLift := hi (hO.to Y) initial_to_Y_rlp
  have hr : iY ≫ sqY.lift = 𝟙 O := sqY.fac_left
  have heq : Q.map (collapse false) ≫ Q.map (hO.to Y) =
      Q.map (collapse true) ≫ Q.map (hO.to Y) := by
    rw [← Q.map_comp, ← Q.map_comp, maps_equal]
  have hcomp (b : Bool) :
      Q.map (collapse b) ≫ Q.map (hO.to Y) = q.app B ≫ collapse b ≫ iY := by
    change Q.map (collapse b) ≫ (initialArrows hO ⋙ D.Z).map (hO.to Y) = _
    rw [h Y, ← Category.assoc]
    change (Q.map (collapse b) ≫ q.app O) ≫ iY = _
    rw [q.naturality, Functor.id_map, Category.assoc]
  rw [hcomp false, hcomp true] at heq
  apply collapse_ne
  have heq' := congr_arg (fun f : Q.obj B ⟶ Q.obj Y => s ≫ f ≫ sqY.lift) heq
  have cancel (b : Bool) :
      s ≫ (q.app B ≫ collapse b ≫ iY) ≫ sqY.lift = collapse b := by
    simp only [← Category.assoc, hs', Category.id_comp]
    rw [Category.assoc, hr, Category.comp_id]
  exact (cancel false).symm.trans (heq'.trans (cancel true))

lemma counterexample (h : type_of% @OMA.S_mo_315699.main) : False := by
  have F : FunctorialFactorizationData (cofibrations C) (trivialFibrations C) := by
    rw [trivialFib]
    exact functorialFactorizationData gen.rlp.llp gen.rlp
  have G : FunctorialFactorizationData (trivialCofibrations C) (fibrations C) := by
    rw [trivialCof]
    exact functorialFactorizationData gen.rlp.llp gen.rlp
  obtain ⟨D, hD⟩ := h (C := C) generated F G O hO
  exact obstruction D hD

end OMA.P_mo_315699

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315699.main) :=
  OMA.P_mo_315699.counterexample
