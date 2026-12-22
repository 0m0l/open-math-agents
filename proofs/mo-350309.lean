import OMAStatements.S_mo_350309

/-! Three finite parallel-arrow shapes give incompatible counts for a classifier. -/

open CategoryTheory Limits Opposite

open OMA.S_mo_350309

namespace OMA.P_mo_350309

universe u v
noncomputable section

-- Covering sieves contain every arrow whose domain is in the chosen set of objects.
def keeping {C : Type*} [Category* C] (p : C → Prop) : GrothendieckTopology C where
  sieves X := {S | ∀ ⦃Y⦄ (f : Y ⟶ X), p Y → S f}
  top_mem' _ _ _ _ := trivial
  pullback_stable' := by
    intro X Y S f hS Z g hg
    exact hS (g ≫ f) hg
  transitive' := by
    intro X S hS R hR Y f hf
    have h := hR (hS f hf) (𝟙 _) hf
    simpa only [Sieve.pullback_apply, Category.id_comp] using h

open WalkingParallelFamily
open WalkingParallelFamily.Hom (line)

def boundary {I : Type} (X : WalkingParallelFamily I) : Sieve X where
  arrows Y _ := Y ≠ X
  downward_closed := by
    intro Y Z f hf g
    change WalkingParallelFamily.Hom I Y X at f
    change WalkingParallelFamily.Hom I Z Y at g
    cases f with
    | id => exact (hf rfl).elim
    | line i =>
      cases g
      intro h
      cases h

lemma le_boundary {I : Type} {X : WalkingParallelFamily I} {S : Sieve X}
    (h : ¬ S (𝟙 X)) : S ≤ boundary X := by
  intro Y f hf he
  subst Y
  change WalkingParallelFamily.Hom I X X at f
  cases f
  exact h hf

lemma boundary_cover_iff {I : Type} (p : WalkingParallelFamily I → Prop)
    (X : WalkingParallelFamily I) : boundary X ∈ keeping p X ↔ ¬ p X := by
  constructor
  · intro h hp
    exact h (𝟙 X) hp rfl
  · intro h Y f hp he
    exact h (he ▸ hp)

-- For a parallel-arrow category, the two boundary sieves determine every cover.
lemma keeping_surj {I : Type} (J : GrothendieckTopology (WalkingParallelFamily I)) :
    keeping (fun X => boundary X ∉ J X) = J := by
  apply GrothendieckTopology.ext
  funext X
  apply Set.ext
  intro S
  change (∀ ⦃Y⦄ (f : Y ⟶ X), boundary Y ∉ J Y → S f) ↔ S ∈ J X
  constructor
  · intro h
    by_cases hX : boundary X ∈ J X
    · refine J.transitive hX S (fun {Y} {f} hf => ?_)
      change Y ≠ X at hf
      change WalkingParallelFamily.Hom I Y X at f
      cases f with
      | id => exact (hf rfl).elim
      | line i =>
        by_cases h0 : boundary (zero : WalkingParallelFamily I) ∈ J zero
        · refine J.superset_covering (S := boundary zero) ?_ h0
          intro Y g hg
          change Y ≠ (zero : WalkingParallelFamily I) at hg
          change WalkingParallelFamily.Hom I Y zero at g
          cases g
          exact (hg rfl).elim
        · rw [(Sieve.mem_iff_pullback_eq_top (S := S) (line i)).mp (h (line i) h0)]
          exact J.top_mem _
    · exact J.covering_of_eq_top (Sieve.id_mem_iff_eq_top.mp (h (𝟙 X) hX))
  · intro h Y f hY
    by_contra hmiss
    apply hY
    refine J.superset_covering (le_boundary ?_) (J.pullback_stable f h)
    simpa [Sieve.pullback_apply] using hmiss

def parallelTopologies (I : Type) : GrothendieckTopology (WalkingParallelFamily I) ≃ Bool × Bool := by
  classical
  exact {
    toFun J := (decide (boundary zero ∉ J zero), decide (boundary one ∉ J one))
    invFun b := keeping (fun X => match X with | zero => b.1 = true | one => b.2 = true)
    left_inv J := by
      convert keeping_surj J using 2
      funext X
      cases X <;> simp
    right_inv b := by
      apply Prod.ext
      · change decide (boundary zero ∉ keeping _ zero) = b.1
        cases b.1 <;> simp [boundary_cover_iff]
      · change decide (boundary one ∉ keeping _ one) = b.2
        cases b.2 <;> simp [boundary_cover_iff] }

/- To assemble the right adjoint, first take the product of the pointwise right
adjoints. The equalizer imposes naturality along each arrow of the index category. -/
section Assembly

variable {E : Type u} [Category.{v} E] [HasFiniteLimits E]
variable {D J : Type*} [Category* D] [Category* J]
variable [Finite J] [Finite (Arrow J)]
variable (F : E ⥤ J ⥤ D) (R : J → (D ⥤ E))
  (adj : ∀ j, F.flip.obj j ⊣ R j)

abbrev rightProduct (Y : J ⥤ D) : E := ∏ᶜ fun j => (R j).obj (Y.obj j)

abbrev compatibilityProduct (Y : J ⥤ D) : E :=
  ∏ᶜ fun a : Arrow J => (R a.left).obj (Y.obj a.right)

def lhs (Y : J ⥤ D) : rightProduct R Y ⟶ compatibilityProduct R Y :=
  Pi.lift fun a => (adj a.left).homEquiv _ _
    ((F.obj _).map a.hom ≫
      ((adj a.right).homEquiv _ _).symm (Pi.π (fun j => (R j).obj (Y.obj j)) a.right))

def rhs (Y : J ⥤ D) : rightProduct R Y ⟶ compatibilityProduct R Y :=
  Pi.lift fun a => (adj a.left).homEquiv _ _
    (((adj a.left).homEquiv _ _).symm (Pi.π (fun j => (R j).obj (Y.obj j)) a.left)
      ≫ Y.map a.hom)

def unpack {Y : J ⥤ D} {X : E} (h : X ⟶ rightProduct R Y) (j : J) :
    (F.obj X).obj j ⟶ Y.obj j :=
  ((adj j).homEquiv _ _).symm (h ≫ Pi.π (fun j => (R j).obj (Y.obj j)) j)

set_option maxHeartbeats 1500000 in
lemma compatible {Y : J ⥤ D} {X : E} (h : X ⟶ rightProduct R Y) :
    h ≫ lhs F R adj Y = h ≫ rhs F R adj Y ↔
    ∀ (a : Arrow J), (F.obj X).map a.hom ≫ unpack F R adj h a.right =
      unpack F R adj h a.left ≫ Y.map a.hom := by
  have hl (a : Arrow J) :
      h ≫ lhs F R adj Y ≫ Pi.π _ a =
        (adj a.left).homEquiv _ _ ((F.obj X).map a.hom ≫ unpack F R adj h a.right) := by
    rw [lhs, Pi.lift_π, ← (adj a.left).homEquiv_naturality_left]
    apply congrArg ((adj a.left).homEquiv X (Y.obj a.right))
    change (F.flip.obj a.left).map h ≫ (F.flip.map a.hom).app (rightProduct R Y) ≫ _ =
      (F.flip.map a.hom).app X ≫ unpack F R adj h a.right
    rw [NatTrans.naturality_assoc]
    exact congrArg ((F.obj X).map a.hom ≫ ·)
      ((adj a.right).homEquiv_naturality_left_symm h _).symm
  have hr (a : Arrow J) :
      h ≫ rhs F R adj Y ≫ Pi.π _ a =
        (adj a.left).homEquiv _ _ (unpack F R adj h a.left ≫ Y.map a.hom) := by
    rw [rhs, Pi.lift_π, ← (adj a.left).homEquiv_naturality_left, ← Category.assoc]
    exact congrArg (fun k => (adj a.left).homEquiv X (Y.obj a.right) (k ≫ Y.map a.hom))
      ((adj a.left).homEquiv_naturality_left_symm h _).symm
  constructor
  · intro eq a
    apply ((adj a.left).homEquiv _ _).injective
    rw [← hl, ← hr, ← Category.assoc, ← Category.assoc, eq]
  · intro eq
    apply Pi.hom_ext
    intro a
    rw [Category.assoc, Category.assoc, hl, hr, eq]

abbrev adjointObject (Y : J ⥤ D) : E := equalizer (lhs F R adj Y) (rhs F R adj Y)

def pack {X : E} {Y : J ⥤ D} (η : F.obj X ⟶ Y) : X ⟶ rightProduct R Y :=
  Pi.lift fun j => (adj j).homEquiv _ _ (η.app j)

omit [Finite (Arrow J)] in
lemma unpack_pack {X : E} {Y : J ⥤ D} (η : F.obj X ⟶ Y) (j : J) :
    unpack F R adj (pack F R adj η) j = η.app j := by
  rw [unpack, pack, Pi.lift_π, Equiv.symm_apply_apply]

set_option maxHeartbeats 1500000 in
def assembleLift {X : E} {Y : J ⥤ D} (η : F.obj X ⟶ Y) : X ⟶ adjointObject F R adj Y :=
  equalizer.lift (pack F R adj η) ((compatible F R adj _).2 (by
    intro a
    rw [unpack_pack, unpack_pack]
    exact η.naturality a.hom))

lemma assembleLift_ι {X : E} {Y : J ⥤ D} (η : F.obj X ⟶ Y) :
    assembleLift F R adj η ≫ equalizer.ι _ _ = pack F R adj η :=
  equalizer.lift_ι _ _

set_option maxHeartbeats 1500000 in
def assembleHom {X : E} {Y : J ⥤ D} (h : X ⟶ adjointObject F R adj Y) : F.obj X ⟶ Y where
  app := unpack F R adj (h ≫ equalizer.ι _ _)
  naturality := fun j k f => (compatible F R adj _).1
    (by
      rw [Category.assoc, Category.assoc, equalizer.condition]) (Arrow.mk f)

set_option maxHeartbeats 1500000 in
def assemblyEquiv (X : E) (Y : J ⥤ D) :
    (F.obj X ⟶ Y) ≃ (X ⟶ adjointObject F R adj Y) where
  toFun := assembleLift F R adj
  invFun := assembleHom F R adj
  left_inv η := by
    ext j
    change unpack F R adj (assembleLift F R adj η ≫ equalizer.ι _ _) j = η.app j
    rw [assembleLift_ι, unpack_pack]
  right_inv h := by
    apply equalizer.hom_ext
    rw [assembleLift_ι]
    apply Pi.hom_ext
    intro j
    rw [pack, Pi.lift_π]
    exact Equiv.apply_symm_apply _ _

set_option maxHeartbeats 1500000 in
lemma assemblyEquiv_natural (X' X : E) (Y : J ⥤ D) (f : X' ⟶ X) (g : F.obj X ⟶ Y) :
    assemblyEquiv F R adj X' Y (F.map f ≫ g) = f ≫ assemblyEquiv F R adj X Y g := by
  change assembleLift F R adj (F.map f ≫ g) = f ≫ assembleLift F R adj g
  apply equalizer.hom_ext
  rw [assembleLift_ι, Category.assoc, assembleLift_ι]
  apply Pi.hom_ext
  intro j
  simp only [pack, Category.assoc, Pi.lift_π, NatTrans.comp_app]
  exact (adj j).homEquiv_naturality_left _ _

set_option maxHeartbeats 1500000 in
lemma assemble_isLeftAdjoint (h : ∀ j, (F.flip.obj j).IsLeftAdjoint) : F.IsLeftAdjoint := by
  letI (j : J) : (F.flip.obj j).IsLeftAdjoint := h j
  let R j := (F.flip.obj j).rightAdjoint
  let adj j := Adjunction.ofIsLeftAdjoint (F.flip.obj j)
  exact (Adjunction.adjunctionOfEquivRight (assemblyEquiv F R adj)
    (assemblyEquiv_natural F R adj)).isLeftAdjoint

end Assembly

section GeometricMorphisms

variable {E : Type u} [Category.{v} E]

abbrev Shape (I : Type) := WalkingParallelFamily I
abbrev Source (I : Type) := (Shape I)ᵒᵖ ⥤ Type
abbrev Image (E : Type u) [Category.{v} E] (I : Type) := InverseImage (Source I) E
abbrev Points (E : Type u) [Category.{v} E] := InverseImage Type E

def cls {I : Type} (F : Image E I) : Geometric (Source I) E :=
  Quotient.mk _ F

lemma cls_eq {I : Type} {F G : Image E I} :
    cls F = cls G ↔ Nonempty (F.val ≅ G.val) :=
  ⟨fun h => Quotient.exact (s := inverseImageSetoid _ _) h,
    fun h => Quotient.sound (s := inverseImageSetoid _ _) h⟩

abbrev eval {I : Type} (F : Image E I) (x : Shape I) : Points E := by
  letI := F.property.1
  letI := F.property.2
  exact ⟨F.val.flip.obj (op x), by
    change PreservesFiniteLimits (F.val ⋙ (evaluation _ _).obj (op x)) ∧
      (F.val ⋙ (evaluation _ _).obj (op x)).IsLeftAdjoint
    exact ⟨inferInstance, inferInstance⟩⟩

abbrev edgeHom {I : Type} (i : I) : (zero : Shape I) ⟶ one := line i

abbrev edge {I : Type} (F : Image E I) (i : I) :
    (eval F one).val ⟶ (eval F zero).val :=
  F.val.flip.map (edgeHom i).op

def evalIso {I : Type} {F G : Image E I}
    (e : F.val ≅ G.val) (x : Shape I) :
    (eval F x).val ≅ (eval G x).val :=
  ((flipFunctor E (Shape I)ᵒᵖ Type).mapIso e).app (op x)

lemma edge_naturality {I : Type} {F G : Image E I} (e : F.val ≅ G.val) (i : I) :
    edge F i ≫ (evalIso e zero).hom = (evalIso e one).hom ≫ edge G i :=
  ((flipFunctor E (Shape I)ᵒᵖ Type).mapIso e).hom.naturality (edgeHom i).op

def imageIso {I : Type} {F G : Image E I}
    (e : ∀ x, (eval F x).val ≅ (eval G x).val)
    (he : ∀ i, edge F i ≫ (e zero).hom = (e one).hom ≫ edge G i) : F.val ≅ G.val := by
  let n : F.val.flip ≅ G.val.flip := NatIso.ofComponents (fun x => e (unop x)) (by
    intro x y f
    obtain ⟨x⟩ := x
    obtain ⟨y⟩ := y
    let g : y ⟶ x := f.unop
    have hf : f = g.op := rfl
    rw [hf]
    clear hf
    generalize g = k
    clear g f
    change WalkingParallelFamily.Hom I y x at k
    cases k with
    | id x =>
      change F.val.flip.map (𝟙 (op x)) ≫ (e x).hom =
        (e x).hom ≫ G.val.flip.map (𝟙 (op x))
      calc
        _ = 𝟙 (F.val.flip.obj (op x)) ≫ (e x).hom :=
          congrArg (· ≫ (e x).hom) (F.val.flip.map_id (op x))
        _ = (e x).hom := Category.id_comp _
        _ = (e x).hom ≫ 𝟙 (G.val.flip.obj (op x)) := (Category.comp_id _).symm
        _ = _ := congrArg ((e x).hom ≫ ·) (G.val.flip.map_id (op x)).symm
    | line i => exact he i)
  exact (flipFunctor (Shape I)ᵒᵖ E Type).mapIso n

abbrev shapeMap {I K : Type} (s : I → K) : Shape I ⥤ Shape K :=
  parallelFamily fun i => line (s i)

abbrev changeShape {I K : Type} (s : I → K) (F : Image E K) : Image E I := by
  let L := (shapeMap s).op
  letI := F.property.1
  letI := F.property.2
  letI : ((Functor.whiskeringLeft _ _ Type).obj L).IsLeftAdjoint :=
    (L.ranAdjunction (Type : Type 1)).isLeftAdjoint
  exact ⟨F.val ⋙ (Functor.whiskeringLeft _ _ Type).obj L, inferInstance, inferInstance⟩

def pullClass {I K : Type} (s : I → K) :
    Geometric (Source K) E → Geometric (Source I) E :=
  Quotient.map (changeShape s) (fun _ _ ⟨e⟩ =>
    ⟨Functor.isoWhiskerRight e ((Functor.whiskeringLeft _ _ Type).obj (shapeMap s).op)⟩)

def arrowOpEquiv (C : Type*) [Category* C] : Arrow Cᵒᵖ ≃ Arrow C where
  toFun a := Arrow.mk a.hom.unop
  invFun a := Arrow.mk a.hom.op
  left_inv a := by cases a; rfl
  right_inv a := by cases a; rfl

instance finiteShape (I : Type) : Finite (Shape I) :=
  Finite.of_injective (fun x : Shape I => x = one) (by
    intro x y h
    cases x <;> cases y <;> simp_all)

instance finiteShapeOp (I : Type) : Finite (Shape I)ᵒᵖ :=
  Finite.of_injective unop Opposite.unop_injective

instance finiteOppositeArrow (I : Type) [Finite I] : Finite (Arrow (Shape I)ᵒᵖ) :=
  Finite.of_equiv (Option (Option I))
    ((WalkingParallelFamily.arrowEquiv (J := I)).symm.trans (arrowOpEquiv (Shape I)).symm)

set_option maxHeartbeats 1500000 in
abbrev parallelImage [HasFiniteLimits E] {I : Type} [Finite I]
    (p q : Points E) (f : I → (p.val ⟶ q.val)) : Image E I := by
  let D := (parallelFamily (fun i => (f i).op)).leftOp
  have hp (j : (Shape I)ᵒᵖ) : PreservesFiniteLimits (D.obj j) := by
    obtain ⟨j⟩ := j
    cases j
    · exact q.property.1
    · exact p.property.1
  have ha (j : (Shape I)ᵒᵖ) : (D.obj j).IsLeftAdjoint := by
    obtain ⟨j⟩ := j
    cases j
    · exact q.property.2
    · exact p.property.2
  refine ⟨D.flip, preservesFiniteLimits_of_evaluation _ hp, ?_⟩
  exact assemble_isLeftAdjoint _ ha

lemma surj_if_inj {A B : Type*} {f : A → B} (e : A ≃ Bool × Bool)
    (e' : B ≃ Bool × Bool) (h : Function.Injective f) : Function.Surjective f := by
  have hi : Function.Injective (e' ∘ f ∘ e.symm) := e'.injective.comp (h.comp e.symm.injective)
  have hs := Finite.surjective_of_injective hi
  intro b
  obtain ⟨a, ha⟩ := hs (e' b)
  exact ⟨e.symm a, e'.injective ha⟩

variable [HasFiniteLimits E]

-- Repeating an arrow induces an injection on classes from the single-arrow shape
-- to the parallel-pair shape. Both sets have four elements, so every pair repeats an arrow.
lemma thin_points
    (e₁ : Geometric (Source PUnit) E ≃ Bool × Bool)
    (e₂ : Geometric (Source Bool) E ≃ Bool × Bool)
    (p q : Points E) (f g : p.val ⟶ q.val) : f = g := by
  let diagonal : Geometric (Source PUnit) E → Geometric (Source Bool) E :=
    pullClass (fun _ => PUnit.unit)
  have hinj : Function.Injective diagonal := by
    intro a b h
    induction a using Quotient.inductionOn with
    | _ A =>
      induction b using Quotient.inductionOn with
      | _ B =>
        change cls (changeShape (fun _ : Bool => PUnit.unit) A) =
          cls (changeShape (fun _ : Bool => PUnit.unit) B) at h
        obtain ⟨i⟩ := cls_eq.mp h
        apply cls_eq.mpr
        refine ⟨imageIso (fun x => by
          cases x with
          | zero => exact evalIso i zero
          | one => exact evalIso i one) (fun j => ?_)⟩
        cases j
        exact edge_naturality i false
  let H : Image E Bool := parallelImage p q (fun b => if b then f else g)
  obtain ⟨a, ha⟩ := surj_if_inj e₁ e₂ hinj (cls H)
  induction a using Quotient.inductionOn with
  | _ A =>
    change cls (changeShape (fun _ : Bool => PUnit.unit) A) = cls H at ha
    obtain ⟨i⟩ := cls_eq.mp ha
    have h₁ := edge_naturality i true
    have h₂ := edge_naturality i false
    change edge A PUnit.unit ≫ (evalIso i zero).hom = (evalIso i one).hom ≫ f at h₁
    change edge A PUnit.unit ≫ (evalIso i zero).hom = (evalIso i one).hom ≫ g at h₂
    exact (cancel_epi (evalIso i one).hom).mp (h₁.symm.trans h₂)

omit [HasFiniteLimits E] in
lemma restriction_inj
    (thin : ∀ (p q : Points E) (f g : p.val ⟶ q.val), f = g) :
    Function.Injective (pullClass (E := E) (fun x : Empty => x.elim : Empty → PUnit)) := by
  intro a b h
  induction a using Quotient.inductionOn with
  | _ A =>
    induction b using Quotient.inductionOn with
    | _ B =>
      change cls (changeShape (fun x : Empty => (x.elim : PUnit)) A) =
        cls (changeShape (fun x : Empty => (x.elim : PUnit)) B) at h
      obtain ⟨i⟩ := cls_eq.mp h
      apply cls_eq.mpr
      refine ⟨imageIso (fun x => by
        cases x with
        | zero => exact evalIso i zero
        | one => exact evalIso i one) (fun j => ?_)⟩
      exact thin _ _ _ _

-- Once maps between fixed points are unique, restriction to just the endpoints
-- is injective. Equal cardinalities give a map in each direction between any two points.
lemma points_iso
    (e₀ : Geometric (Source Empty) E ≃ Bool × Bool)
    (e₁ : Geometric (Source PUnit) E ≃ Bool × Bool)
    (thin : ∀ (p q : Points E) (f g : p.val ⟶ q.val), f = g)
    (p q : Points E) : Nonempty (p.val ≅ q.val) := by
  let s : Empty → PUnit := Empty.elim
  have hs := surj_if_inj e₁ e₀ (restriction_inj thin)
  have arrow (A B : Points E) : Nonempty (A.val ⟶ B.val) := by
    let H : Image E Empty := parallelImage A B Empty.elim
    obtain ⟨a, ha⟩ := hs (cls H)
    induction a using Quotient.inductionOn with
    | _ F =>
      change cls (changeShape s F) = cls H at ha
      obtain ⟨i⟩ := cls_eq.mp ha
      exact ⟨(evalIso i one).inv ≫ edge F PUnit.unit ≫ (evalIso i zero).hom⟩
  obtain ⟨f⟩ := arrow p q
  obtain ⟨g⟩ := arrow q p
  exact ⟨⟨f, g, thin p p _ _, thin q q _ _⟩⟩

lemma no_classifier
    (e₀ : Geometric (Source Empty) E ≃ Bool × Bool)
    (e₁ : Geometric (Source PUnit) E ≃ Bool × Bool)
    (e₂ : Geometric (Source Bool) E ≃ Bool × Bool) : False := by
  have thin := thin_points e₁ e₂
  have h : Subsingleton (Geometric (Source Empty) E) := ⟨by
    intro a b
    induction a using Quotient.inductionOn with
    | _ A =>
      induction b using Quotient.inductionOn with
      | _ B =>
        exact cls_eq.mpr ⟨imageIso (fun x => (points_iso e₀ e₁ thin (eval A x) (eval B x)).some)
          (fun i => i.elim)⟩⟩
  have eq := congrArg e₀ (h.elim (e₀.symm (false, false)) (e₀.symm (true, true)))
  simp at eq

end GeometricMorphisms

end

end OMA.P_mo_350309

open OMA.P_mo_350309 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350309.main) := by
  rintro ⟨E, cat, ⟨fin, _, _⟩, h⟩
  letI := cat
  letI := fin
  exact no_classifier
    ((h (Shape Empty) inferInstance).some.trans (parallelTopologies Empty))
    ((h (Shape PUnit) inferInstance).some.trans (parallelTopologies PUnit))
    ((h (Shape Bool) inferInstance).some.trans (parallelTopologies Bool))
