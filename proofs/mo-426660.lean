import OMAStatements.S_mo_426660

open CategoryTheory Functor
open OMA.S_mo_426660

namespace OMA.P_mo_426660

inductive Fork where
  | left
  | right
  | tip

instance : PartialOrder Fork where
  le x y := x = y ∨ y = .tip
  le_refl _ := Or.inl rfl
  le_trans _ _ _ h k := k.elim (fun e => e ▸ h) Or.inr
  le_antisymm x y h k := by
    rcases h with e | ht
    · exact e
    · rcases k with e | ht'
      · exact e.symm
      · exact ht'.trans ht.symm

private def thinFunctor {A B : Type} [Preorder A] [Preorder B]
    (f : A → B) (hf : Monotone f) : A ⥤ B where
  obj := f
  map g := homOfLE (hf (leOfHom g))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private def thinNat {A B : Type} [Preorder A] [Preorder B] {F G : A ⥤ B}
    (h : ∀ x, F.obj x ≤ G.obj x) : F ⟶ G where
  app x := homOfLE (h x)
  naturality _ _ _ := Subsingleton.elim _ _

private def qSource : Fork ⥤ Fin 1 := thinFunctor (fun _ => 0) (fun _ _ _ => le_rfl)

private def sectionSource : Fin 1 ⥤ Fork :=
  thinFunctor (fun _ => .tip) (fun _ _ _ => le_rfl)

private def collapse : Fork → Bool
  | .right => false
  | _ => true

private def qTarget : Fork ⥤ Bool := thinFunctor collapse (by
  intro x y h
  rcases (show x = y ∨ y = .tip from h) with rfl | rfl
  · exact le_rfl
  · cases x <;> decide)

private def sectionTarget : Bool ⥤ Fork := thinFunctor
  (fun b => if b then .tip else .right) (by
    intro x y h
    cases x <;> cases y
    · exact le_rfl
    · exact Or.inr rfl
    · exact False.elim ((by decide : ¬ true ≤ false) h)
    · exact le_rfl)

private def weak {A B : Type} [Category.{0} A] [Preorder B] (q : A ⥤ B) :
    MorphismProperty A :=
  (MorphismProperty.isomorphisms B).inverseImage q

private lemma iso_obj_eq {B : Type} [PartialOrder B] {x y : B} (g : x ⟶ y)
    [IsIso g] : x = y :=
  le_antisymm (leOfHom g) (leOfHom (inv g))

private lemma iso_of_obj_eq {B : Type} [PartialOrder B] {x y : B} (g : x ⟶ y)
    (h : x = y) : IsIso g := by
  subst y
  rw [Subsingleton.elim g (𝟙 x)]
  infer_instance

private lemma weak_homotopical {A B : Type} [Category.{0} A] [PartialOrder B]
    (q : A ⥤ B) : Homotopical (weak q) := by
  refine ⟨⟨fun x => ?_⟩, ?_⟩
  · change IsIso (q.map (𝟙 x))
    rw [q.map_id]
    infer_instance
  · intro a b c d f g h hfg hgh
    have : IsIso (q.map (f ≫ g)) := hfg
    have : IsIso (q.map (g ≫ h)) := hgh
    have hac := iso_obj_eq (q.map (f ≫ g))
    have hbd := iso_obj_eq (q.map (g ≫ h))
    have hab : q.obj a = q.obj b :=
      le_antisymm (leOfHom (q.map f)) (by
        rw [hac]
        exact leOfHom (q.map g))
    have hbc := hab.symm.trans hac
    have hcd := hbc.symm.trans hbd
    exact ⟨iso_of_obj_eq _ hab, iso_of_obj_eq _ hbc, iso_of_obj_eq _ hcd,
      iso_of_obj_eq _ (hab.trans hbd)⟩

private lemma reflective_localization {A B : Type} [PartialOrder A] [PartialOrder B]
    (q : A ⥤ B) (s : B ⥤ A) (unit : ∀ a, a ≤ s.obj (q.obj a))
    (eq : ∀ b, q.obj (s.obj b) = b) : q.IsLocalization (weak q) := by
  have : s.Full := ⟨fun {x y} f => ⟨homOfLE (by
    simpa only [eq] using leOfHom (q.map f)), Subsingleton.elim _ _⟩⟩
  have : s.Faithful := ⟨fun {_ _ _ _} _ => Subsingleton.elim _ _⟩
  let adj : q ⊣ s :=
    { unit := thinNat unit
      counit := thinNat (fun b => le_of_eq (eq b))
      left_triangle_components := fun _ => Subsingleton.elim _ _
      right_triangle_components := fun _ => Subsingleton.elim _ _ }
  exact adj.isLocalization

private instance : qSource.IsLocalization (weak qSource) :=
  reflective_localization qSource sectionSource
    (fun _ => Or.inr rfl) (fun _ => Subsingleton.elim _ _)

private instance : qTarget.IsLocalization (weak qTarget) :=
  reflective_localization qTarget sectionTarget
    (by intro a; cases a <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (by intro b; cases b <;> rfl)

private abbrev original : Fork ⥤ Fork := 𝟭 Fork

private def derived : Fin 1 ⥤ Bool :=
  thinFunctor (fun _ => false) (fun _ _ _ => le_rfl)

private def comparison : qSource ⋙ derived ⟶ original ⋙ qTarget :=
  thinNat (fun x => by change false ≤ collapse x; cases x <;> decide)

private lemma total : derived.IsLeftDerivedFunctor comparison (weak qSource) := by
  refine ⟨⟨⟨Limits.IsTerminal.ofUniqueHom (fun e => ?_) (fun e m => ?_)⟩⟩⟩
  · refine CostructuredArrow.homMk (thinNat (fun b => ?_)) (by
      ext a
      exact Subsingleton.elim _ _)
    have h := leOfHom (e.hom.app Fork.right)
    have hb : qSource.obj Fork.right = b := Subsingleton.elim _ _
    change e.left.obj (qSource.obj Fork.right) ≤ false at h
    exact hb ▸ h
  · apply CostructuredArrow.hom_ext
    apply NatTrans.ext
    funext a
    exact Subsingleton.elim _ _

private lemma noPointSet : ¬ ∃ (P : Fork ⥤ Fork) (ε : P ⟶ original)
    (R : Fin 1 ⥤ Bool) (i : qSource ⋙ R ≅ P ⋙ qTarget),
    R.IsLeftDerivedFunctor (i.hom ≫ whiskerRight ε qTarget) (weak qSource) := by
  rintro ⟨P, ε, R, i, _⟩
  have left : P.obj Fork.left = Fork.left := by
    rcases (show P.obj Fork.left = Fork.left ∨ Fork.left = Fork.tip from
      leOfHom (ε.app Fork.left)) with h | h
    · exact h
    · cases h
  have right : P.obj Fork.right = Fork.right := by
    rcases (show P.obj Fork.right = Fork.right ∨ Fork.right = Fork.tip from
      leOfHom (ε.app Fork.right)) with h | h
    · exact h
    · cases h
  have impossible := i.inv.app Fork.left ≫ i.hom.app Fork.right
  change collapse (P.obj Fork.left) ⟶ collapse (P.obj Fork.right) at impossible
  rw [left, right] at impossible
  exact (by decide : ¬ true ≤ false) (leOfHom impossible)

end OMA.P_mo_426660

open OMA.P_mo_426660 in
theorem OMA.solution : type_of% @OMA.S_mo_426660.main := by
  exact ⟨{
    Source := Fork
    Target := Fork
    HoSource := Fin 1
    HoTarget := Bool
    WSource := weak qSource
    WTarget := weak qTarget
    sourceHomotopical := weak_homotopical qSource
    targetHomotopical := weak_homotopical qTarget
    qSource := qSource
    qTarget := qTarget
    F := original
    derived := derived
    comparison := comparison
    total := total
    noPointSet := noPointSet }⟩
