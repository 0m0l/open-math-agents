import OMAStatements.S_mo_265924

open OMA.S_mo_265924
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open CategoryTheory.Limits.CompleteLattice

namespace OMA.P_mo_265924

abbrev C := Finset (Fin 3)

def principal (x : C) : Finset C := Finset.univ.filter (· ⊆ x)
def small : Finset C := principal {0} ∪ principal {1}
def large : Finset C := Finset.univ.erase Finset.univ
def family : Finset (Finset C) := Finset.univ.image principal ∪ {small, large}
abbrev E := ↥family

def p (x : C) : E := ⟨principal x, by simp [family]⟩
def a : E := p {2}
def b : E := ⟨small, by simp [family]⟩
def c : E := ⟨large, by simp [family]⟩
def t : E := p Finset.univ

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem closed : ∀ x y : E, x.val ∩ y.val ∈ family := by decide

instance : SemilatticeInf E where
  inf x y := ⟨x.val ∩ y.val, closed x y⟩
  inf_le_left _ _ := Finset.inter_subset_left
  inf_le_right _ _ := Finset.inter_subset_right
  le_inf _ _ _ := Finset.subset_inter

instance : OrderTop E where
  top := t
  le_top x := by
    change x.val ⊆ principal Finset.univ
    simp [principal]

noncomputable instance : InfSet E where
  sInf s := by classical exact s.toFinset.inf id

set_option maxHeartbeats 4000000 in
noncomputable instance : CompleteLattice E where
  __ := (inferInstance : SemilatticeInf E)
  __ := (inferInstance : OrderTop E)
  __ := completeLatticeOfInf E (fun s => by
    classical
    change IsGLB s (s.toFinset.inf id)
    have h : IsGLB (↑s.toFinset : Set E) (s.toFinset.inf id) := Finset.isGLB_inf_id
    rwa [Set.coe_toFinset] at h)

abbrev D := ULift.{1} E

instance : LargeCategory D := uliftCategory E

instance : HasLimits D := Adjunction.has_limits_of_equivalence (ULift.equivalence (C := E)).inverse
instance : HasColimits D := Adjunction.has_colimits_of_equivalence (ULift.equivalence (C := E)).inverse

instance (x y : D) : Subsingleton (x ⟶ y) := by
  change Subsingleton (x.down ⟶ y.down)
  infer_instance

def ph : InfTopHom C E where
  toFun := p
  map_inf' x y := by
    apply Subtype.ext
    change principal (x ∩ y) = principal x ∩ principal y
    ext z
    simp [principal, Finset.subset_inter_iff]
  map_top' := rfl

def inc : C ⥤ D := (OrderHomClass.toOrderHom ph).toFunctor ⋙ (ULift.equivalence (C := E)).functor

instance : PreservesFiniteLimits inc := by
  unfold inc
  apply comp_preservesFiniteLimits

theorem mem_iff (x : C) (y : E) : p x ≤ y ↔ x ∈ y.val := by
  have h : ∀ (x : C) (y : E), p x ≤ y ↔ x ∈ y.val := by decide
  exact h x y

instance : inc.Full where
  map_surjective {x y} f := by
    have hf : p x ≤ p y := leOfHom f
    exact ⟨homOfLE (by simpa [p, principal] using (mem_iff x (p y)).mp hf), Subsingleton.elim _ _⟩

instance : inc.Faithful where
  map_injective := fun _ => Subsingleton.elim _ _

theorem coexp (x : C) : (coprodRight x).IsRightAdjoint := by
  let h : GaloisConnection (fun y : C => y \ x) (fun y => y ⊔ x) := by
    intro u v
    exact sdiff_le_iff' (α := C)
  exact (h.adjunction.ofNatIsoRight (show h.monotone_u.functor ≅ coprodRight x from NatIso.ofComponents
    (fun y => eqToIso (coprod_eq_sup y x).symm) (by intros; subsingleton))).isRightAdjoint

noncomputable def initial (x : C) (h : IsInitial x) : IsInitial (inc.obj x) := by
  have hx : x = ⊥ := (h.uniqueUpToIso isInitialBot).to_eq
  subst x
  refine IsInitial.ofUniqueHom (fun y => ?_) ?_
  ·
    exact homOfLE ((mem_iff _ _).2 (by
      have : ∀ y : E, (⊥ : C) ∈ y.val := by decide
      exact this y.down))
  · intros; subsingleton

noncomputable def densAdj : elementsColimit inc ⊣ restrictedYoneda inc :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun P Y => {
      toFun := fun f => {
        app := fun X => TypeCat.ofHom (fun z =>
          colimit.ι ((CategoryOfElements.π P).leftOp ⋙ inc) (op ⟨X,z⟩) ≫ f)
        naturality := by intros; ext z; subsingleton }
      invFun := fun g => colimit.desc ((CategoryOfElements.π P).leftOp ⋙ inc) {
        pt := Y
        ι := {
          app := fun j => g.app j.unop.1 j.unop.2
          naturality := by intros; subsingleton } }
      left_inv := by intro f; exact Subsingleton.elim _ _
      right_inv := by intro g; ext X z; subsingleton }
    homEquiv_naturality_left_symm := by intros; subsingleton
    homEquiv_naturality_right := by intros; ext X z; subsingleton }

theorem dense : IsIso densAdj.counit := by
  haveI (Y : D) : IsIso (densAdj.counit.app Y) := by
    let F := (CategoryOfElements.π ((restrictedYoneda inc).obj Y)).leftOp ⋙ inc
    let Z := (elementsColimit inc).obj ((restrictedYoneda inc).obj Y)
    have h : Y.down ≤ Z.down := by
      intro x hx
      have f : inc.obj x ⟶ Y := homOfLE ((mem_iff _ _).2 hx)
      have g : inc.obj x ⟶ Z := colimit.ι F (op ⟨op x,f⟩)
      exact (mem_iff _ _).1 (leOfHom g)
    exact ⟨homOfLE h, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  exact NatIso.isIso_of_isIso_app _

theorem calcTensor (u v w : E) (h : ∀ x y : C, x ∈ u.val → y ∈ v.val → x ∪ y ∈ w.val)
    (k : ∀ z : E, (∀ x y : C, x ∈ u.val → y ∈ v.val → x ∪ y ∈ z.val) → w ≤ z) :
    colimitCoprod inc (ULift.up u) (ULift.up v) = ULift.up w := by
  let F := pairCoprodDiagram inc (ULift.up u) (ULift.up v)
  apply ULift.down_injective
  apply le_antisymm
  · exact leOfHom (colimit.desc F {
      pt := ULift.up w
      ι := {
        app := fun j => by
          change inc.obj (j.1.unop.1.unop ⨿ j.2.unop.1.unop) ⟶ ULift.up w
          rw [coprod_eq_sup]
          exact homOfLE ((mem_iff _ _).2 (h _ _ ((mem_iff _ _).1 (leOfHom j.1.unop.2)) ((mem_iff _ _).1 (leOfHom j.2.unop.2))))
        naturality := by intros; subsingleton } })
  · apply k
    intro x y hx hy
    have f : inc.obj x ⟶ ULift.up u := homOfLE ((mem_iff _ _).2 hx)
    have g : inc.obj y ⟶ ULift.up v := homOfLE ((mem_iff _ _).2 hy)
    have q : inc.obj (x ⨿ y) ⟶ colimitCoprod inc (ULift.up u) (ULift.up v) :=
      colimit.ι F (op ⟨op x,f⟩, op ⟨op y,g⟩)
    rw [coprod_eq_sup] at q
    exact (mem_iff _ _).1 (leOfHom q)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem tensor_aa : colimitCoprod inc (ULift.up a) (ULift.up a) = ULift.up a :=
  calcTensor _ _ _ (by decide) (by decide)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem tensor_ab : colimitCoprod inc (ULift.up a) (ULift.up b) = ULift.up c :=
  calcTensor _ _ _ (by decide) (by decide)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem tensor_ac : colimitCoprod inc (ULift.up a) (ULift.up c) = ULift.up t :=
  calcTensor _ _ _ (by decide) (by decide)

end OMA.P_mo_265924

open OMA.P_mo_265924

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_265924.main) := by
  intro h
  obtain ⟨M, S, e⟩ := @h D inferInstance inferInstance inferInstance
    (monoidalOfHasFiniteCoproducts D) (symmetricOfHasFiniteCoproducts D) (initialIsInitial)
    C inferInstance inferInstance inferInstance coexp inc inferInstance inferInstance
    inferInstance initial ⟨densAdj, dense⟩
  letI := M
  have he (x y : D) : x ⊗ y = colimitCoprod inc x y := by
    obtain ⟨i⟩ := e x y
    exact ULift.down_injective (le_antisymm (leOfHom i.hom) (leOfHom i.inv))
  have eq : (ULift.up a ⊗ ULift.up a) ⊗ ULift.up b = ULift.up a ⊗ (ULift.up a ⊗ ULift.up b) := by
    let i := α_ (ULift.up a : D) (ULift.up a) (ULift.up b)
    exact ULift.down_injective (le_antisymm (leOfHom i.hom) (leOfHom i.inv))
  rw [he (ULift.up a) (ULift.up a), tensor_aa, he (ULift.up a) (ULift.up b), tensor_ab,
    he (ULift.up a) (ULift.up c), tensor_ac] at eq
  have hn : c ≠ t := by decide
  exact hn (congrArg ULift.down eq)
