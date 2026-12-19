import OMAStatements.S_mo_143277

open OMA.S_mo_143277 CategoryTheory Limits

namespace OMA.P_mo_143277

universe u v u₁ v₁ u₂ v₂

section RegularEquiv

noncomputable def regularEpiMapOfPreserves {C₁ : Type u₁} [Category.{v₁} C₁]
    {C₂ : Type u₂} [Category.{v₂} C₂] (F : C₁ ⥤ C₂)
    [PreservesColimitsOfShape WalkingParallelPair F]
    {X Y : C₁} {f : X ⟶ Y} (h : RegularEpi f) : RegularEpi (F.map f) where
  W := F.obj h.W
  left := F.map h.left
  right := F.map h.right
  w := by rw [← F.map_comp, h.w, F.map_comp]
  isColimit := by
    let α : parallelPair h.left h.right ⋙ F ≅ parallelPair (F.map h.left) (F.map h.right) :=
      NatIso.ofComponents (fun j => match j with | .zero => Iso.refl _ | .one => Iso.refl _)
        (by rintro j₁ j₂ (_ | _ | _) <;> simp)
    refine IsColimit.equivOfNatIsoOfIso α
      (F.mapCocone (Cofork.ofπ f h.w))
      (Cofork.ofπ (F.map f) (by rw [← F.map_comp, h.w, F.map_comp]))
      (Cocone.ext (Iso.refl _) (by rintro (_ | _) <;> simp [α]))
      (isColimitOfPreserves F h.isColimit)

lemma isRegularEpi_of_equivalence_map {C₁ : Type u₁} [Category.{v₁} C₁]
    {C₂ : Type u₂} [Category.{v₂} C₂] (e : C₁ ≌ C₂)
    {X Y : C₁} {f : X ⟶ Y} [hf : IsRegularEpi f] : IsRegularEpi (e.functor.map f) :=
  ⟨⟨regularEpiMapOfPreserves e.functor hf.regularEpi.some⟩⟩

lemma isRegularEpi_of_equivalence_counit {C₁ : Type u₁} [Category.{v₁} C₁]
    {C₂ : Type u₂} [Category.{v₂} C₂] (e : C₁ ≌ C₂)
    {X Y : C₂} {f : X ⟶ Y} [IsRegularEpi (e.functor.map (e.inverse.map f))] :
    IsRegularEpi f := by
  have h1 : IsRegularEpi (e.functor.map (e.inverse.map f)) := inferInstance
  refine ⟨⟨RegularEpi.ofArrowIso ?_ h1.regularEpi.some⟩⟩
  exact Arrow.isoMk (e.counitIso.app X) (e.counitIso.app Y) (e.counitIso.hom.naturality f).symm

noncomputable def regularOfEquivalence {C₁ : Type u₁} [Category.{v₁} C₁]
    {C₂ : Type u₂} [Category.{v₂} C₂] (e : C₁ ≌ C₂) [Regular C₁] : Regular C₂ where
  out J _ _ := Adjunction.hasLimitsOfShape_of_equivalence e.inverse
  hasCoequalizer_of_isKernelPair {X Y Z} {f} {g₁ g₂} hk := by
    have hk' : IsKernelPair (e.inverse.map f) (e.inverse.map g₁) (e.inverse.map g₂) :=
      hk.map e.inverse
    haveI : HasCoequalizer (e.inverse.map g₁) (e.inverse.map g₂) :=
      Regular.hasCoequalizer_of_isKernelPair hk'
    haveI : HasColimit (parallelPair (e.inverse.map g₁) (e.inverse.map g₂) ⋙ e.functor) :=
      inferInstance
    have isoD : parallelPair (e.inverse.map g₁) (e.inverse.map g₂) ⋙ e.functor ≅
        parallelPair g₁ g₂ :=
      NatIso.ofComponents
        (fun j => match j with
          | .zero => e.counitIso.app Z
          | .one => e.counitIso.app X)
        (by
          rintro j₁ j₂ (_ | _ | _)
          · exact e.counitIso.hom.naturality g₁
          · exact e.counitIso.hom.naturality g₂
          · simp)
    exact hasColimit_of_iso isoD.symm
  regularEpiIsStableUnderBaseChange := by
    constructor
    intro X Y P S f g p q hpb hg
    have : IsRegularEpi g := hg
    have : IsRegularEpi (e.inverse.map g) := isRegularEpi_of_equivalence_map e.symm
    have hpb' : IsPullback (e.inverse.map p) (e.inverse.map q) (e.inverse.map g) (e.inverse.map f) :=
      hpb.map e.inverse
    have : IsRegularEpi (e.inverse.map q) :=
      Regular.regularEpiIsStableUnderBaseChange.of_isPullback hpb' ‹IsRegularEpi (e.inverse.map g)›
    have : IsRegularEpi (e.functor.map (e.inverse.map q)) :=
      isRegularEpi_of_equivalence_map e
    exact isRegularEpi_of_equivalence_counit e

end RegularEquiv

section ArrowFintypeCat

noncomputable instance fintypeQuot {α : Type} [Fintype α] (r : α → α → Prop) :
    Fintype (Quot r) := by
  classical
  exact Fintype.ofSurjective (Quot.mk r) Quot.exists_rep

noncomputable def arrowCoequalizer {Z X : Arrow FintypeCat.{0}} (f g : Z ⟶ X) :
    HasCoequalizer f g := by
  let rl : X.left → X.left → Prop := fun a b => ∃ z : Z.left, f.left z = a ∧ g.left z = b
  let rr : X.right → X.right → Prop := fun a b => ∃ z : Z.right, f.right z = a ∧ g.right z = b
  let Ql : FintypeCat.{0} := FintypeCat.of (Quot rl)
  let Qr : FintypeCat.{0} := FintypeCat.of (Quot rr)
  let qhom : Ql ⟶ Qr := FintypeCat.homMk (Quot.lift (fun a => Quot.mk rr (X.hom a)) (by
    rintro a b ⟨z, rfl, rfl⟩
    apply Quot.sound
    refine ⟨Z.hom z, ?_, ?_⟩
    · exact (ConcreteCategory.congr_hom f.w z).symm
    · exact (ConcreteCategory.congr_hom g.w z).symm))
  let Q : Arrow FintypeCat.{0} := Arrow.mk qhom
  let π : X ⟶ Q := Arrow.homMk (FintypeCat.homMk (Quot.mk rl)) (FintypeCat.homMk (Quot.mk rr)) rfl
  have wπ : f ≫ π = g ≫ π := by
    ext a
    · exact Quot.sound ⟨a, rfl, rfl⟩
    · exact Quot.sound ⟨a, rfl, rfl⟩
  refine HasColimit.mk ⟨Cofork.ofπ π wπ, Cofork.IsColimit.mk _ ?_ ?_ ?_⟩
  · intro s
    let dl : Q.left ⟶ s.pt.left := FintypeCat.homMk (Quot.lift s.π.left (by
      rintro a b ⟨z, rfl, rfl⟩
      exact ConcreteCategory.congr_hom (congrArg (fun k : Z ⟶ s.pt => k.left) s.condition) z))
    let dr : Q.right ⟶ s.pt.right := FintypeCat.homMk (Quot.lift s.π.right (by
      rintro a b ⟨z, rfl, rfl⟩
      exact ConcreteCategory.congr_hom (congrArg (fun k : Z ⟶ s.pt => k.right) s.condition) z))
    refine Arrow.homMk dl dr ?_
    ext x
    refine Quot.inductionOn x (fun a => ?_)
    exact ConcreteCategory.congr_hom s.π.w a
  · intro s
    ext a <;> rfl
  · intro s m hm
    ext x
    · refine Quot.inductionOn x (fun a => ?_)
      exact ConcreteCategory.congr_hom (congrArg (fun k : X ⟶ s.pt => k.left) hm) a
    · refine Quot.inductionOn x (fun a => ?_)
      exact ConcreteCategory.congr_hom (congrArg (fun k : X ⟶ s.pt => k.right) hm) a

lemma arrow_surj_of_epi {X Y : Arrow FintypeCat.{0}} (φ : X ⟶ Y) [Epi φ] :
    Function.Surjective φ.left ∧ Function.Surjective φ.right := by
  classical
  constructor
  · intro y
    let T : Arrow FintypeCat.{0} :=
      Arrow.mk (FintypeCat.homMk (fun _ : Bool => PUnit.unit) :
        FintypeCat.of Bool ⟶ FintypeCat.of PUnit)
    let u₁ : Y ⟶ T := Arrow.homMk (FintypeCat.homMk (fun _ => true))
      (FintypeCat.homMk (fun _ => PUnit.unit)) rfl
    let u₂ : Y ⟶ T := Arrow.homMk
      (FintypeCat.homMk (fun b => decide (∃ x : X.left, φ.left x = b)))
      (FintypeCat.homMk (fun _ => PUnit.unit)) rfl
    have heq : φ ≫ u₁ = φ ≫ u₂ := by
      ext x
      · change true = decide (∃ x' : X.left, φ.left x' = φ.left x)
        simp only [true_eq_decide_iff]
        exact ⟨x, rfl⟩
      · rfl
    have h := cancel_epi φ |>.mp heq
    have hy := ConcreteCategory.congr_hom (congrArg (fun k : Y ⟶ T => k.left) h) y
    change true = decide (∃ x : X.left, φ.left x = y) at hy
    exact of_decide_eq_true hy.symm
  · intro y
    let T : Arrow FintypeCat.{0} := Arrow.mk (𝟙 (FintypeCat.of Bool))
    let u₁ : Y ⟶ T := Arrow.homMk (FintypeCat.homMk (fun _ => true))
      (FintypeCat.homMk (fun _ => true)) rfl
    let u₂ : Y ⟶ T := Arrow.homMk
      (FintypeCat.homMk (fun a => decide (∃ x : X.right, φ.right x = Y.hom a)))
      (FintypeCat.homMk (fun b => decide (∃ x : X.right, φ.right x = b))) rfl
    have heq : φ ≫ u₁ = φ ≫ u₂ := by
      ext x
      · change true = decide (∃ x' : X.right, φ.right x' = Y.hom (φ.left x))
        simp only [true_eq_decide_iff]
        exact ⟨X.hom x, (ConcreteCategory.congr_hom φ.w x).symm⟩
      · change true = decide (∃ x' : X.right, φ.right x' = φ.right x)
        simp only [true_eq_decide_iff]
        exact ⟨x, rfl⟩
    have h := cancel_epi φ |>.mp heq
    have hy := ConcreteCategory.congr_hom (congrArg (fun k : Y ⟶ T => k.right) h) y
    change true = decide (∃ x : X.right, φ.right x = y) at hy
    exact of_decide_eq_true hy.symm

noncomputable def arrow_regularEpi_of_surj {X Y : Arrow FintypeCat.{0}} (φ : X ⟶ Y)
    (hl : Function.Surjective φ.left) (hr : Function.Surjective φ.right) : RegularEpi φ := by
  classical
  let Kl := { p : X.left × X.left // φ.left p.1 = φ.left p.2 }
  let Kr := { q : X.right × X.right // φ.right q.1 = φ.right q.2 }
  let khom : FintypeCat.of Kl ⟶ FintypeCat.of Kr :=
    FintypeCat.homMk (fun p => ⟨(X.hom p.1.1, X.hom p.1.2), by
      have h1 : Y.hom (φ.left p.1.1) = φ.right (X.hom p.1.1) := ConcreteCategory.congr_hom φ.w p.1.1
      have h2 : Y.hom (φ.left p.1.2) = φ.right (X.hom p.1.2) := ConcreteCategory.congr_hom φ.w p.1.2
      rw [← h1, ← h2, p.2]⟩)
  let K : Arrow FintypeCat.{0} := Arrow.mk khom
  let k₁ : K ⟶ X := Arrow.homMk (FintypeCat.homMk (fun p => p.1.1))
    (FintypeCat.homMk (fun q => q.1.1)) rfl
  let k₂ : K ⟶ X := Arrow.homMk (FintypeCat.homMk (fun p => p.1.2))
    (FintypeCat.homMk (fun q => q.1.2)) rfl
  have wk : k₁ ≫ φ = k₂ ≫ φ := by
    ext p
    · exact p.2
    · exact p.2
  refine ⟨K, k₁, k₂, wk, Cofork.IsColimit.mk _ ?_ ?_ ?_⟩
  · intro s
    let dl : Y.left ⟶ s.pt.left := FintypeCat.homMk (fun y => s.π.left (hl y).choose)
    let dr : Y.right ⟶ s.pt.right := FintypeCat.homMk (fun y => s.π.right (hr y).choose)
    have hdl : ∀ x : X.left, dl (φ.left x) = s.π.left x := fun x => by
      have hp : φ.left (hl (φ.left x)).choose = φ.left x := (hl (φ.left x)).choose_spec
      exact ConcreteCategory.congr_hom (congrArg (fun k : K ⟶ s.pt => k.left) s.condition)
        ⟨((hl (φ.left x)).choose, x), hp⟩
    have hdr : ∀ x : X.right, dr (φ.right x) = s.π.right x := fun x => by
      have hp : φ.right (hr (φ.right x)).choose = φ.right x := (hr (φ.right x)).choose_spec
      exact ConcreteCategory.congr_hom (congrArg (fun k : K ⟶ s.pt => k.right) s.condition)
        ⟨((hr (φ.right x)).choose, x), hp⟩
    refine Arrow.homMk dl dr ?_
    ext y
    obtain ⟨x, rfl⟩ := hl y
    change s.pt.hom (dl (φ.left x)) = dr (Y.hom (φ.left x))
    rw [hdl x]
    have hw : Y.hom (φ.left x) = φ.right (X.hom x) := ConcreteCategory.congr_hom φ.w x
    rw [hw, hdr (X.hom x)]
    exact ConcreteCategory.congr_hom s.π.w x
  · intro s
    ext x
    · have hp : φ.left (hl (φ.left x)).choose = φ.left x := (hl (φ.left x)).choose_spec
      exact ConcreteCategory.congr_hom (congrArg (fun k : K ⟶ s.pt => k.left) s.condition)
        ⟨((hl (φ.left x)).choose, x), hp⟩
    · have hp : φ.right (hr (φ.right x)).choose = φ.right x := (hr (φ.right x)).choose_spec
      exact ConcreteCategory.congr_hom (congrArg (fun k : K ⟶ s.pt => k.right) s.condition)
        ⟨((hr (φ.right x)).choose, x), hp⟩
  · intro s m hm
    ext y
    · obtain ⟨x, rfl⟩ := hl y
      have h1 := ConcreteCategory.congr_hom (congrArg (fun k : X ⟶ s.pt => k.left) hm) x
      have hp : φ.left (hl (φ.left x)).choose = φ.left x := (hl (φ.left x)).choose_spec
      have h2 := ConcreteCategory.congr_hom (congrArg (fun k : K ⟶ s.pt => k.left) s.condition)
        ⟨((hl (φ.left x)).choose, x), hp⟩
      exact h1.trans h2.symm
    · obtain ⟨x, rfl⟩ := hr y
      have h1 := ConcreteCategory.congr_hom (congrArg (fun k : X ⟶ s.pt => k.right) hm) x
      have hp : φ.right (hr (φ.right x)).choose = φ.right x := (hr (φ.right x)).choose_spec
      have h2 := ConcreteCategory.congr_hom (congrArg (fun k : K ⟶ s.pt => k.right) s.condition)
        ⟨((hr (φ.right x)).choose, x), hp⟩
      exact h1.trans h2.symm

lemma arrow_surj_of_isPullback {X Y P B : Arrow FintypeCat.{0}}
    {f : X ⟶ B} {g : Y ⟶ B} {p : P ⟶ X} {q : P ⟶ Y}
    (hpb : IsPullback p q f g)
    (hl : Function.Surjective g.left) (hr : Function.Surjective g.right) :
    Function.Surjective p.left ∧ Function.Surjective p.right := by
  constructor
  · intro x
    let IL : Arrow FintypeCat.{0} := Arrow.mk (𝟙 (FintypeCat.of PUnit))
    obtain ⟨y, hy⟩ := hl (f.left x)
    let α : IL ⟶ X := Arrow.homMk (FintypeCat.homMk (fun _ => x))
      (FintypeCat.homMk (fun _ => X.hom x)) rfl
    let β : IL ⟶ Y := Arrow.homMk (FintypeCat.homMk (fun _ => y))
      (FintypeCat.homMk (fun _ => Y.hom y)) rfl
    have hcomm : α ≫ f = β ≫ g := by
      ext u
      · exact hy.symm
      · change f.right (X.hom x) = g.right (Y.hom y)
        have h1 : B.hom (f.left x) = f.right (X.hom x) := ConcreteCategory.congr_hom f.w x
        have h2 : B.hom (g.left y) = g.right (Y.hom y) := ConcreteCategory.congr_hom g.w y
        rw [← h1, ← h2, hy]
    let γ : IL ⟶ P := hpb.lift α β hcomm
    refine ⟨γ.left PUnit.unit, ?_⟩
    exact ConcreteCategory.congr_hom (congrArg (fun k : IL ⟶ X => k.left) (hpb.lift_fst α β hcomm)) PUnit.unit
  · intro x
    let IR : Arrow FintypeCat.{0} :=
      Arrow.mk (FintypeCat.homMk Empty.elim : FintypeCat.of Empty ⟶ FintypeCat.of PUnit)
    obtain ⟨y, hy⟩ := hr (f.right x)
    let α : IR ⟶ X := Arrow.homMk (FintypeCat.homMk Empty.elim)
      (FintypeCat.homMk (fun _ => x)) (by ext e; exact Empty.elim e)
    let β : IR ⟶ Y := Arrow.homMk (FintypeCat.homMk Empty.elim)
      (FintypeCat.homMk (fun _ => y)) (by ext e; exact Empty.elim e)
    have hcomm : α ≫ f = β ≫ g := by
      ext u
      · exact Empty.elim u
      · exact hy.symm
    let γ : IR ⟶ P := hpb.lift α β hcomm
    refine ⟨γ.right PUnit.unit, ?_⟩
    exact ConcreteCategory.congr_hom (congrArg (fun k : IR ⟶ X => k.right) (hpb.lift_fst α β hcomm)) PUnit.unit

noncomputable instance : Regular (Arrow FintypeCat.{0}) where
  hasCoequalizer_of_isKernelPair {_ _ _ _ g₁ g₂} _ := arrowCoequalizer g₁ g₂
  regularEpiIsStableUnderBaseChange := by
    constructor
    intro X Y P S f g p q hpb hg
    have : IsRegularEpi g := hg
    have : Epi g := hg.regularEpi.some.epi
    obtain ⟨hl, hr⟩ := arrow_surj_of_epi g
    obtain ⟨hql, hqr⟩ := arrow_surj_of_isPullback hpb.flip hl hr
    exact ⟨⟨arrow_regularEpi_of_surj q hql hqr⟩⟩

end ArrowFintypeCat

section CoreflectiveSubcategory

def surjProp : ObjectProperty (Arrow FintypeCat.{0}) :=
  fun X => Function.Surjective X.hom

abbrev D := surjProp.FullSubcategory

def F_incl : D ⥤ Arrow FintypeCat.{0} := surjProp.ι

noncomputable def G_coref : Arrow FintypeCat.{0} ⥤ D where
  obj X := by
    classical
    refine ⟨Arrow.mk (FintypeCat.homMk (fun a : X.left => (⟨X.hom a, a, rfl⟩ : Set.range X.hom)) :
      X.left ⟶ FintypeCat.of (Set.range X.hom)), ?_⟩
    rintro ⟨y, a, rfl⟩
    exact ⟨a, rfl⟩
  map {X Y} φ := by
    classical
    refine ObjectProperty.homMk (Arrow.homMk φ.left
      (FintypeCat.homMk (fun b : Set.range X.hom =>
        ⟨φ.right b.1, by
          rcases b.2 with ⟨a, ha⟩
          refine ⟨φ.left a, ?_⟩
          have hw : Y.hom (φ.left a) = φ.right (X.hom a) := ConcreteCategory.congr_hom φ.w a
          rw [hw, ha]⟩)) ?_)
    ext a
    apply Subtype.ext
    exact ConcreteCategory.congr_hom φ.w a
  map_id X := by
    apply ObjectProperty.hom_ext
    ext a
    · rfl
    · apply Subtype.ext; rfl
  map_comp f g := by
    apply ObjectProperty.hom_ext
    ext a
    · rfl
    · apply Subtype.ext; rfl

noncomputable def adjDG : F_incl ⊣ G_coref where
  unit := {
    app := fun A => ObjectProperty.homMk (Arrow.homMk (𝟙 A.obj.left)
      (FintypeCat.homMk (fun b : A.obj.right => (⟨b, A.property b⟩ : Set.range A.obj.hom)))
      (by ext a; apply Subtype.ext; rfl))
    naturality := fun _ _ _ => by
      apply ObjectProperty.hom_ext
      ext a
      · rfl
      · apply Subtype.ext; rfl
  }
  counit := {
    app := fun X => Arrow.homMk (𝟙 X.left)
      (FintypeCat.homMk (fun b : Set.range X.hom => b.1)) rfl
    naturality := fun _ _ _ => by
      ext a <;> rfl
  }
  left_triangle_components A := by
    ext a <;> rfl
  right_triangle_components X := by
    apply ObjectProperty.hom_ext
    ext a
    · rfl
    · apply Subtype.ext; rfl

end CoreflectiveSubcategory

section Counterexample

def A_obj : D :=
  ⟨Arrow.mk (FintypeCat.homMk (fun x : Fin 4 =>
    match x with
    | ⟨0, _⟩ => (0 : Fin 2)
    | ⟨1, _⟩ => (1 : Fin 2)
    | ⟨2, _⟩ => (0 : Fin 2)
    | ⟨3, _⟩ => (1 : Fin 2)) : FintypeCat.of (Fin 4) ⟶ FintypeCat.of (Fin 2)), by
    intro y
    change Fin 2 at y
    match y with
    | ⟨0, _⟩ => exact ⟨(0 : Fin 4), rfl⟩
    | ⟨1, _⟩ => exact ⟨(1 : Fin 4), rfl⟩⟩

def C_obj : D :=
  ⟨Arrow.mk (FintypeCat.homMk (fun _ : Fin 3 => (0 : Fin 1)) :
    FintypeCat.of (Fin 3) ⟶ FintypeCat.of (Fin 1)),
    fun _ => ⟨(0 : Fin 3), Subsingleton.elim (α := Fin 1) _ _⟩⟩

def C'_obj : D :=
  ⟨Arrow.mk (FintypeCat.homMk (fun _ : Fin 2 => (0 : Fin 1)) :
    FintypeCat.of (Fin 2) ⟶ FintypeCat.of (Fin 1)),
    fun _ => ⟨(0 : Fin 2), Subsingleton.elim (α := Fin 1) _ _⟩⟩

def P_obj : D :=
  ⟨Arrow.mk (𝟙 (FintypeCat.of (Fin 2))), fun y => ⟨y, rfl⟩⟩

def g_hom : A_obj ⟶ C_obj :=
  ObjectProperty.homMk (Arrow.homMk
    (FintypeCat.homMk (fun x : Fin 4 =>
      match x with
      | ⟨0, _⟩ => (0 : Fin 3)
      | ⟨1, _⟩ => (1 : Fin 3)
      | ⟨2, _⟩ => (2 : Fin 3)
      | ⟨3, _⟩ => (2 : Fin 3)))
    (FintypeCat.homMk (fun _ : Fin 2 => (0 : Fin 1)))
    (by ext x; rfl))

def f_hom : C'_obj ⟶ C_obj :=
  ObjectProperty.homMk (Arrow.homMk
    (FintypeCat.homMk (fun x : Fin 2 =>
      match x with
      | ⟨0, _⟩ => (0 : Fin 3)
      | ⟨1, _⟩ => (1 : Fin 3)))
    (𝟙 (FintypeCat.of (Fin 1)))
    (by ext x; rfl))

def p_hom : P_obj ⟶ C'_obj :=
  ObjectProperty.homMk (Arrow.homMk
    (𝟙 (FintypeCat.of (Fin 2)))
    (FintypeCat.homMk (fun _ : Fin 2 => (0 : Fin 1)))
    (by ext x; rfl))

def q_hom : P_obj ⟶ A_obj :=
  ObjectProperty.homMk (Arrow.homMk
    (FintypeCat.homMk (fun x : Fin 2 =>
      match x with
      | ⟨0, _⟩ => (0 : Fin 4)
      | ⟨1, _⟩ => (1 : Fin 4)))
    (𝟙 (FintypeCat.of (Fin 2)))
    (by
      ext x
      change Fin 2 at x
      match x with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl))

lemma sq_comm : p_hom ≫ f_hom = q_hom ≫ g_hom := by
  apply ObjectProperty.hom_ext
  ext x
  · change Fin 2 at x
    match x with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  · rfl

lemma isPullback_counterexample : IsPullback p_hom q_hom f_hom g_hom := by
  refine IsPullback.of_isLimit
    (PullbackCone.isLimitAux' (PullbackCone.mk p_hom q_hom sq_comm) (fun s => ?_))
  have hcomm : ∀ w : s.pt.obj.left,
      f_hom.hom.left (s.fst.hom.left w) = g_hom.hom.left (s.snd.hom.left w) := fun w =>
    ConcreteCategory.congr_hom (congrArg (fun k : s.pt ⟶ C_obj => k.hom.left) s.condition) w
  have hv : ∀ w : s.pt.obj.left, q_hom.hom.left (s.fst.hom.left w) = s.snd.hom.left w := by
    intro w
    have hc := hcomm w
    generalize s.fst.hom.left w = a at hc ⊢
    generalize s.snd.hom.left w = b at hc ⊢
    change Fin 2 at a
    change Fin 4 at b
    match a, b with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨1, _⟩, ⟨1, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ => exact absurd (show (0 : Fin 3) = 1 from hc) (by decide)
    | ⟨0, _⟩, ⟨2, _⟩ => exact absurd (show (0 : Fin 3) = 2 from hc) (by decide)
    | ⟨0, _⟩, ⟨3, _⟩ => exact absurd (show (0 : Fin 3) = 2 from hc) (by decide)
    | ⟨1, _⟩, ⟨0, _⟩ => exact absurd (show (1 : Fin 3) = 0 from hc) (by decide)
    | ⟨1, _⟩, ⟨2, _⟩ => exact absurd (show (1 : Fin 3) = 2 from hc) (by decide)
    | ⟨1, _⟩, ⟨3, _⟩ => exact absurd (show (1 : Fin 3) = 2 from hc) (by decide)
  refine ⟨ObjectProperty.homMk (Arrow.homMk s.fst.hom.left s.snd.hom.right ?_), ?_, ?_, ?_⟩
  · ext w
    have h1 := hv w
    have h2 := ConcreteCategory.congr_hom s.snd.hom.w w
    change s.fst.hom.left w = s.snd.hom.right (s.pt.obj.hom w)
    have h2' : A_obj.obj.hom (s.snd.hom.left w) = s.snd.hom.right (s.pt.obj.hom w) := h2
    rw [← h2', ← h1]
    generalize s.fst.hom.left w = a
    change Fin 2 at a
    match a with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  · apply ObjectProperty.hom_ext
    ext w
    · rfl
    · exact Subsingleton.elim (α := Fin 1) _ _
  · apply ObjectProperty.hom_ext
    ext w
    · exact hv w
    · rfl
  · intro m hm1 hm2
    apply ObjectProperty.hom_ext
    ext w
    · exact ConcreteCategory.congr_hom (congrArg (fun k : s.pt ⟶ C'_obj => k.hom.left) hm1) w
    · exact ConcreteCategory.congr_hom (congrArg (fun k : s.pt ⟶ A_obj => k.hom.right) hm2) w

lemma isRegularEpi_g : IsRegularEpi g_hom := by
  let K : D := ⟨Arrow.mk (𝟙 (FintypeCat.of (Fin 1))), fun y => ⟨y, rfl⟩⟩
  let k₁ : K ⟶ A_obj := ObjectProperty.homMk (Arrow.homMk
    (FintypeCat.homMk (fun _ : Fin 1 => (2 : Fin 4)))
    (FintypeCat.homMk (fun _ : Fin 1 => (0 : Fin 2))) rfl)
  let k₂ : K ⟶ A_obj := ObjectProperty.homMk (Arrow.homMk
    (FintypeCat.homMk (fun _ : Fin 1 => (3 : Fin 4)))
    (FintypeCat.homMk (fun _ : Fin 1 => (1 : Fin 2))) rfl)
  have wk : k₁ ≫ g_hom = k₂ ≫ g_hom := by
    apply ObjectProperty.hom_ext
    ext x
    · rfl
    · rfl
  let desc : ∀ s : Cofork k₁ k₂, C_obj ⟶ s.pt := fun s =>
    ObjectProperty.homMk (Arrow.homMk
      (FintypeCat.homMk (fun x : Fin 3 =>
        match x with
        | ⟨0, _⟩ => s.π.hom.left (0 : Fin 4)
        | ⟨1, _⟩ => s.π.hom.left (1 : Fin 4)
        | ⟨2, _⟩ => s.π.hom.left (2 : Fin 4)))
      (FintypeCat.homMk (fun _ : Fin 1 => s.π.hom.right (0 : Fin 2)))
      (by
        have h01 : s.π.hom.right (0 : Fin 2) = s.π.hom.right (1 : Fin 2) :=
          ConcreteCategory.congr_hom (congrArg (fun k : K ⟶ s.pt => k.hom.right) s.condition) (0 : Fin 1)
        ext x
        change Fin 3 at x
        match x with
        | ⟨0, _⟩ => exact ConcreteCategory.congr_hom s.π.hom.w (0 : Fin 4)
        | ⟨1, _⟩ => exact (ConcreteCategory.congr_hom s.π.hom.w (1 : Fin 4)).trans h01.symm
        | ⟨2, _⟩ => exact ConcreteCategory.congr_hom s.π.hom.w (2 : Fin 4)))
  refine ⟨⟨K, k₁, k₂, wk, Cofork.IsColimit.mk _ desc ?_ ?_⟩⟩
  · intro s
    have h23 : s.π.hom.left (2 : Fin 4) = s.π.hom.left (3 : Fin 4) :=
      ConcreteCategory.congr_hom (congrArg (fun k : K ⟶ s.pt => k.hom.left) s.condition) (0 : Fin 1)
    have h01 : s.π.hom.right (0 : Fin 2) = s.π.hom.right (1 : Fin 2) :=
      ConcreteCategory.congr_hom (congrArg (fun k : K ⟶ s.pt => k.hom.right) s.condition) (0 : Fin 1)
    change g_hom ≫ desc s = s.π
    apply ObjectProperty.hom_ext
    ext x
    · change Fin 4 at x
      match x with
      | ⟨0, _⟩ => simp [desc, g_hom, ObjectProperty.homMk]; rfl
      | ⟨1, _⟩ => simp [desc, g_hom, ObjectProperty.homMk]; rfl
      | ⟨2, _⟩ => simp [desc, g_hom, ObjectProperty.homMk]; rfl
      | ⟨3, _⟩ => simp [desc, g_hom, ObjectProperty.homMk]; exact h23
    · change Fin 2 at x
      match x with
      | ⟨0, _⟩ => simp [desc, g_hom, ObjectProperty.homMk]; rfl
      | ⟨1, _⟩ => simp [desc, g_hom, ObjectProperty.homMk]; exact h01
  · intro s m hm
    have hm' : g_hom ≫ m = s.π := hm
    apply ObjectProperty.hom_ext
    ext x
    · change Fin 3 at x
      match x with
      | ⟨0, _⟩ =>
        exact ConcreteCategory.congr_hom (congrArg (fun k : A_obj ⟶ s.pt => k.hom.left) hm') (0 : Fin 4)
      | ⟨1, _⟩ =>
        exact ConcreteCategory.congr_hom (congrArg (fun k : A_obj ⟶ s.pt => k.hom.left) hm') (1 : Fin 4)
      | ⟨2, _⟩ =>
        exact ConcreteCategory.congr_hom (congrArg (fun k : A_obj ⟶ s.pt => k.hom.left) hm') (2 : Fin 4)
    · change Fin 1 at x
      match x with
      | ⟨0, _⟩ =>
        exact ConcreteCategory.congr_hom (congrArg (fun k : A_obj ⟶ s.pt => k.hom.right) hm') (0 : Fin 2)

lemma not_isRegularEpi_p : ¬ IsRegularEpi p_hom := by
  rintro ⟨⟨h⟩⟩
  have hleft : h.left.hom.left = h.right.hom.left := by
    have hw := congrArg (fun k : h.W ⟶ C'_obj => k.hom.left) h.w
    ext x
    exact ConcreteCategory.congr_hom hw x
  have heq : h.left = h.right := by
    apply ObjectProperty.hom_ext
    ext x
    · exact ConcreteCategory.congr_hom hleft x
    · obtain ⟨a, rfl⟩ := h.W.property x
      have h1 := ConcreteCategory.congr_hom h.left.hom.w a
      have h2 := ConcreteCategory.congr_hom h.right.hom.w a
      simp [P_obj] at h1 h2
      exact h1.symm.trans ((ConcreteCategory.congr_hom hleft a).trans h2)
  let sec : C'_obj ⟶ P_obj := h.isColimit.desc (Cofork.ofπ (𝟙 P_obj) (by rw [heq]))
  have hsec : p_hom ≫ sec = 𝟙 P_obj := h.isColimit.fac (Cofork.ofπ (𝟙 P_obj) (by rw [heq])) .one
  have h0 := ConcreteCategory.congr_hom (congrArg (fun k : P_obj ⟶ P_obj => k.hom.right) hsec) (0 : Fin 2)
  have h1 := ConcreteCategory.congr_hom (congrArg (fun k : P_obj ⟶ P_obj => k.hom.right) hsec) (1 : Fin 2)
  dsimp [p_hom, P_obj, ObjectProperty.homMk] at h0 h1
  have h01 : (0 : Fin 2) = 1 := h0.symm.trans h1
  exact absurd h01 (by decide)

lemma not_regular_D : ¬ Regular D := by
  intro hreg
  have : Regular D := hreg
  have : IsRegularEpi g_hom := isRegularEpi_g
  have hp : IsRegularEpi p_hom :=
    Regular.regularEpiIsStableUnderBaseChange.of_isPullback
      isPullback_counterexample.flip isRegularEpi_g
  exact not_isRegularEpi_p hp

end Counterexample

lemma disproof_aux.{u', v'}
    (h : ∀ (C : Type u') [Category.{v'} C] [Regular C] (W : MorphismProperty C)
      [W.HasRightCalculusOfFractions], Regular W.Localization) : False := by
  let e : Arrow FintypeCat.{0} ≌ ULiftHom.{v'} (ULift.{u'} (Arrow FintypeCat.Skeleton.{0})) :=
    (Functor.mapArrowEquivalence FintypeCat.Skeleton.equivalence.symm).trans
      (ULiftHomULiftCategory.equiv.{v', u', 0, 0} (Arrow FintypeCat.Skeleton.{0}))
  let C := ULiftHom.{v'} (ULift.{u'} (Arrow FintypeCat.Skeleton.{0}))
  have : Regular C := regularOfEquivalence e
  let F' : D ⥤ C := F_incl ⋙ e.functor
  let G' : C ⥤ D := e.inverse ⋙ G_coref
  have : F_incl.Full := inferInstanceAs surjProp.ι.Full
  have : F_incl.Faithful := inferInstanceAs surjProp.ι.Faithful
  have : F'.Full := Functor.Full.comp F_incl e.functor
  have : F'.Faithful := Functor.Faithful.comp F_incl e.functor
  let adj' : F' ⊣ G' := adjDG.comp e.toAdjunction
  let W : MorphismProperty C := (MorphismProperty.isomorphisms D).inverseImage G'
  have : W.HasRightCalculusOfFractions := adj'.hasRightCalculusOfFractions'
  have : G'.IsLocalization W := adj'.isLocalization_rightAdjoint'
  have : Regular W.Localization := h C W
  let eqv : W.Localization ≌ D := Localization.uniq W.Q G' W
  have : Regular D := regularOfEquivalence eqv
  exact not_regular_D ‹Regular D›

end OMA.P_mo_143277

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_143277.main) :=
  OMA.P_mo_143277.disproof_aux
