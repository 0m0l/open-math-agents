import OMAStatements.S_mo_208009

open CategoryTheory

noncomputable section

namespace OMA.PseudoTensor208009

open OMA.S_mo_208009

inductive Node
  | small
  | large
  | extra (n : ℕ)
  deriving DecidableEq

namespace Node

def width : Node → ℕ
  | small => 1
  | large => 2
  | extra n => 2 ^ (n+2)

def capacity : Node → ℕ
  | small => 2
  | large => 3
  | extra _ => 2

def core : Node → Prop
  | small | large => True
  | extra _ => False

instance (a : Node) : Decidable a.core := by cases a <;> simp only [core] <;> infer_instance

theorem width_pos (a : Node) : 0 < a.width := by cases a <;> simp [width]
theorem capacity_ge (a : Node) : 2 ≤ a.capacity := by cases a <;> simp [capacity]
theorem capacity_core {a : Node} (h : a.core) : a.capacity = a.width+1 := by
  cases a <;> simp_all [core,capacity,width]

end Node

structure Arrow (a b : Node) where
  code : ℕ → ℕ
  at_zero : code 0 = 0
  above : ∀ n, a.width < n → code n = 0
  bounded : ∀ n, code n < b.capacity

theorem Arrow.ext {a b : Node} {f g : Arrow a b} (h : f.code = g.code) : f = g := by
  cases f; cases g; cases h; rfl

def zeroArrow (a b : Node) : Arrow a b :=
  ⟨fun _ => 0, rfl, fun _ _ => rfl, fun _ => by have := b.capacity_ge; omega⟩

def coreCompose {a b c : Node} (f : Arrow a b) (g : Arrow b c) : Arrow a c :=
  ⟨g.code ∘ f.code, by simp [f.at_zero,g.at_zero], fun n hn => by simp [f.above n hn,g.at_zero],
    fun n => g.bounded (f.code n)⟩

def idCode (a : Node) (n : ℕ) := if n=0 ∨ a.width < n then 0 else if a.core then n else 1

def idArrow (a : Node) : Arrow a a where
  code := idCode a
  at_zero := by simp [idCode]
  above n hn := by simp [idCode, hn]
  bounded n := by
    unfold idCode
    split
    · have := a.capacity_ge
      omega
    · rename_i h
      split
      · rename_i ha
        have hcap := a.capacity_core ha
        omega
      · have := a.capacity_ge
        omega

def IsId {a b : Node} (f : Arrow a b) : Prop := a=b ∧ f.code=idCode a

theorem id_at_one (a : Node) : idCode a 1 = 1 := by
  have h := a.width_pos
  simp [idCode, show ¬ a.width < 1 by omega]

theorem zero_not_id (a b : Node) : ¬ IsId (zeroArrow a b) := by
  intro h
  have he := congrFun h.2 1
  rw [id_at_one] at he
  exact Nat.zero_ne_one he

theorem isId_self {a : Node} {f : Arrow a a} : IsId f ↔ f=idArrow a := by
  constructor
  · intro hf
    exact Arrow.ext hf.2
  · rintro rfl
    exact ⟨rfl,rfl⟩

theorem idCode_input {a b : Node} (h : a.core) (f : Arrow a b) (n : ℕ) :
    f.code (idCode a n) = f.code n := by
  by_cases hn : n=0 ∨ a.width<n
  · rcases hn with rfl | hn
    · simp [idCode,f.at_zero]
    · simp [idCode, hn, f.above _ hn, f.at_zero]
  · simp [idCode, hn, h]

theorem idCode_output {a b : Node} (h : b.core) (f : Arrow a b) (n : ℕ) :
    idCode b (f.code n) = f.code n := by
  have hb := f.bounded n
  rw [b.capacity_core h] at hb
  by_cases hz : f.code n = 0
  · simp [idCode,hz]
  · simp [idCode,hz,h,show ¬ b.width < f.code n by omega]

/-- Composition through the two core objects is the usual composition of pointed
maps whenever the two endpoints are not both external. External identities are
handled separately. Every other composite is the zero map. -/
def compose {a b c : Node} (f : Arrow a b) (g : Arrow b c) : Arrow a c := by
  classical
  exact if hf : IsId f then hf.1.symm ▸ g
    else if hg : IsId g then hg.1 ▸ f
    else if b.core ∧ (a.core ∨ c.core) then coreCompose f g else zeroArrow a c

theorem comp_id_left {a b : Node} (f : Arrow a b) : compose (idArrow a) f = f := by
  unfold compose
  rw [dif_pos (show IsId (idArrow a) from ⟨rfl,rfl⟩)]

theorem comp_id_right {a b : Node} (f : Arrow a b) : compose f (idArrow b) = f := by
  by_cases hf : IsId f
  · obtain rfl := hf.1
    have he := isId_self.mp hf
    rw [he, comp_id_left]
  · unfold compose
    rw [dif_neg hf, dif_pos (show IsId (idArrow b) from ⟨rfl,rfl⟩)]

theorem compose_of_non_id {a b c : Node} {f : Arrow a b} {g : Arrow b c}
    (hf : ¬ IsId f) (hg : ¬ IsId g) :
    compose f g = if b.core ∧ (a.core ∨ c.core) then coreCompose f g else zeroArrow a c := by
  classical
  unfold compose
  rw [dif_neg hf,dif_neg hg]

theorem core_compose_agrees {a b c : Node} {f : Arrow a b} {g : Arrow b c}
    (hb : b.core) (hac : a.core ∨ c.core) :
    compose f g = coreCompose f g := by
  by_cases hf : IsId f
  · obtain rfl := hf.1
    rw [isId_self.mp hf, comp_id_left]
    apply Arrow.ext
    funext n
    exact (idCode_input hb g n).symm
  by_cases hg : IsId g
  · obtain rfl := hg.1
    rw [isId_self.mp hg, comp_id_right]
    apply Arrow.ext
    funext n
    exact (idCode_output hb f n).symm
  rw [compose_of_non_id hf hg, if_pos ⟨hb,hac⟩]

theorem zero_comp {a b c : Node} (f : Arrow b c) : compose (zeroArrow a b) f = zeroArrow a c := by
  by_cases hf : IsId f
  · obtain rfl := hf.1
    rw [isId_self.mp hf, comp_id_right]
  rw [compose_of_non_id (zero_not_id a b) hf]
  split
  · apply Arrow.ext
    funext n
    exact f.at_zero
  · rfl

theorem comp_zero {a b c : Node} (f : Arrow a b) : compose f (zeroArrow b c) = zeroArrow a c := by
  by_cases hf : IsId f
  · obtain rfl := hf.1
    rw [isId_self.mp hf, comp_id_left]
  rw [compose_of_non_id hf (zero_not_id b c)]
  split <;> rfl

theorem non_id_ext_comp {a b c : Node} {f : Arrow a b} {g : Arrow b c}
    (hf : ¬ IsId f) (hg : ¬ IsId g) (h : ¬ a.core ∨ ¬ c.core) :
    ¬ IsId (compose f g) := by
  intro hI
  have he := hI.1
  have hn : ¬ (b.core ∧ (a.core ∨ c.core)) := by
    intro hp
    rw [he] at hp h
    exact hp.2.elim (fun hx => h.elim (fun k => k hx) (fun k => k hx))
      (fun hx => h.elim (fun k => k hx) (fun k => k hx))
  rw [compose_of_non_id hf hg, if_neg hn] at hI
  exact zero_not_id a c hI

theorem compose_associative {a b c d : Node} (f : Arrow a b) (g : Arrow b c) (h : Arrow c d) :
    compose (compose f g) h = compose f (compose g h) := by
  classical
  by_cases hf : IsId f
  · obtain rfl := hf.1
    simp only [isId_self.mp hf, comp_id_left]
  by_cases hg : IsId g
  · obtain rfl := hg.1
    simp only [isId_self.mp hg, comp_id_left, comp_id_right]
  by_cases hh : IsId h
  · obtain rfl := hh.1
    simp only [isId_self.mp hh, comp_id_right]
  by_cases hb : b.core
  · by_cases hc : c.core
    · by_cases had : a.core ∨ d.core
      · rw [core_compose_agrees hb (Or.inr hc), core_compose_agrees hc had,
            core_compose_agrees hc (Or.inl hb), core_compose_agrees hb had]
        rfl
      · have ha : ¬ a.core := fun ha => had (Or.inl ha)
        have hd : ¬ d.core := fun hd => had (Or.inr hd)
        rw [compose_of_non_id (non_id_ext_comp hf hg (Or.inl ha)) hh, if_neg (fun h => had h.2),
            compose_of_non_id hf (non_id_ext_comp hg hh (Or.inr hd)), if_neg (fun h => had h.2)]
    · rw [compose_of_non_id (non_id_ext_comp hf hg (Or.inr hc)) hh, if_neg (fun h => hc h.1),
          compose_of_non_id hg hh, if_neg (fun h => hc h.1), comp_zero]
  · rw [compose_of_non_id hf hg, if_neg (fun h => hb h.1), zero_comp,
        compose_of_non_id hf (non_id_ext_comp hg hh (Or.inl hb)), if_neg (fun h => hb h.1)]

instance : Category Node where
  Hom := Arrow
  id := idArrow
  comp := compose
  id_comp := comp_id_left
  comp_id := comp_id_right
  assoc := compose_associative


def arrowEquiv (a b : Node) : Arrow a b ≃ (Fin a.width → Fin b.capacity) where
  toFun f i := ⟨f.code (i.val+1), f.bounded _⟩
  invFun g := {
    code := fun n => if h : 0 < n ∧ n ≤ a.width then (g ⟨n-1, by omega⟩).val else 0
    at_zero := by simp
    above n hn := by simp [show ¬ n ≤ a.width by omega]
    bounded n := by
      split
      · exact (g _).isLt
      · have := b.capacity_ge
        omega }
  left_inv f := by
    apply Arrow.ext
    funext n
    by_cases h : 0 < n ∧ n ≤ a.width
    · simp [h, show n-1+1=n by omega]
    · have hn : n=0 ∨ a.width < n := by omega
      rcases hn with rfl | hn
      · simp [f.at_zero]
      · simp [h, f.above _ hn]
  right_inv g := by
    funext i
    apply Fin.ext
    have hi : 0 < i.val+1 ∧ i.val+1 ≤ a.width := by omega
    simp [hi]

instance arrowFintype (a b : Node) : Fintype (Arrow a b) :=
  Fintype.ofEquiv _ (arrowEquiv a b).symm

theorem arrow_card (a b : Node) :
    Fintype.card (Arrow a b) = b.capacity ^ a.width := by
  rw [Fintype.card_congr (arrowEquiv a b), Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

def selectOne {a b : Node} : Arrow a b where
  code n := if n=1 then 1 else 0
  at_zero := by simp
  above n hn := by
    have ha := a.width_pos
    simp [show n≠1 by omega]
  bounded n := by
    have hb := b.capacity_ge
    split <;> omega

theorem core_retract :
    ∃ (i : Arrow Node.small Node.large) (r : Arrow Node.large Node.small),
      compose i r = idArrow Node.small := by
  refine ⟨selectOne,selectOne,?_⟩
  rw [core_compose_agrees (show Node.large.core from trivial) (Or.inl (show Node.small.core from trivial))]
  apply Arrow.ext
  funext n
  by_cases hn : n=1
  · subst n
    simp [coreCompose, selectOne, idArrow, idCode, Node.width, Node.core]
  · have he : n=0 ∨ 1<n := by omega
    simp [coreCompose, selectOne, idArrow, idCode, Node.width, hn, he]

theorem no_retract_core_extra {a b : Node} (ha : a.core) (hb : ¬ b.core)
    (f : Arrow a b) (g : Arrow b a) : compose f g ≠ idArrow a := by
  have hf : ¬ IsId f := by
    intro h
    exact hb (h.1 ▸ ha)
  have hg : ¬ IsId g := by
    intro h
    exact hb (h.1.symm ▸ ha)
  rw [compose_of_non_id hf hg, if_neg (fun h => hb h.1)]
  exact fun he => zero_not_id a a (isId_self.mpr he)

def tensorNode : Node → Node
  | .small => .large
  | .large => .extra 0
  | .extra n => .extra (n+1)

theorem tensorNode_width (a : Node) : (tensorNode a).width = 2*a.width := by
  cases a with
  | small => rfl
  | large => rfl
  | extra n =>
    change 2 ^ (n+1+2) = 2 * 2 ^ (n+2)
    rw [show n+1+2 = (n+2)+1 by omega, pow_succ, mul_comm]

theorem from_object_card {a t : Node}
    (e : Arrow t Node.small ≃ (Bool → Arrow a Node.small)) :
    t.width = 2 * a.width := by
  have hc := Fintype.card_congr e
  rw [Fintype.card_fun, arrow_card, arrow_card, Fintype.card_bool] at hc
  change 2 ^ t.width = (2 ^ a.width)^2 at hc
  rw [← pow_mul, mul_comm a.width 2] at hc
  exact (pow_right_injective₀ (by decide : (0:ℕ)<2) (by decide : (2:ℕ)≠1)) hc

theorem small_target_core {a : Node} (ha : a.width = 2) : a.core := by
  cases a with
  | small | large => trivial
  | extra n =>
    change 2 ^ (n + 2) = 2 at ha
    rw [pow_add] at ha
    have hp : 0 < 2^n := Nat.two_pow_pos n
    norm_num at ha
    omega

theorem large_target_external {a : Node} (ha : a.width = 4) : ¬ a.core := by
  cases a <;> simp_all [Node.width, Node.core]

theorem no_underlying_functor (F : Node ⥤ Node)
    (h : ∀ a, (F.obj a).width = 2*a.width) : False := by
  obtain ⟨i,r,hir⟩ := core_retract
  have hi : F.map i ≫ F.map r = 𝟙 (F.obj Node.small) := by
    rw [← F.map_comp]
    change F.map (compose i r) = _
    rw [hir]
    exact F.map_id _
  have hsmall := small_target_core (show (F.obj Node.small).width = 2 from h Node.small)
  have hlarge := large_target_external (show (F.obj Node.large).width = 4 from h Node.large)
  exact no_retract_core_extra hsmall hlarge (F.map i) (F.map r) hi


instance arrowCategory (a b : Node) : Category.{0} (Arrow a b) where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

instance arrowCategoryUnique {a b : Node} (f g : Arrow a b) : Unique (f ⟶ g) := inferInstanceAs (Unique PUnit)

def uniqueHomIso {C : Type} [Category C] [∀ x y : C, Unique (x ⟶ y)] (x y : C) : x ≅ y where
  hom := default
  inv := default
  hom_inv_id := Subsingleton.elim _ _
  inv_hom_id := Subsingleton.elim _ _

instance nodeBicategory : Bicategory.{0,0} Node := by
  refine {
    Hom := Arrow
    id := idArrow
    comp := compose
    homCategory := arrowCategory
    whiskerLeft := fun {_ _ _} _ {_ _} _ => PUnit.unit
    whiskerRight := fun {_ _ _} {_ _} _ _ => PUnit.unit
    associator := fun _ _ _ => uniqueHomIso _ _
    leftUnitor := fun _ => uniqueHomIso _ _
    rightUnitor := fun _ => uniqueHomIso _ _
    whiskerLeft_id := ?_
    whiskerLeft_comp := ?_
    id_whiskerLeft := ?_
    comp_whiskerLeft := ?_
    id_whiskerRight := ?_
    comp_whiskerRight := ?_
    whiskerRight_id := ?_
    whiskerRight_comp := ?_
    whisker_assoc := ?_
    whisker_exchange := ?_
    pentagon := ?_
    triangle := ?_ } <;> intros <;> rfl

instance nodeHomUnique {a b : Node} (f g : a ⟶ b) : Unique (f ⟶ g) := by
  change Unique PUnit
  infer_instance

instance nodeStrict : Bicategory.Strict Node where
  id_comp := comp_id_left
  comp_id := comp_id_right
  assoc := compose_associative
  leftUnitor_eqToIso := by intros; apply Iso.ext; exact Subsingleton.elim _ _
  rightUnitor_eqToIso := by intros; apply Iso.ext; exact Subsingleton.elim _ _
  associator_eqToIso := by intros; apply Iso.ext; exact Subsingleton.elim _ _

def betweenChaotic {C D : Type} [Category C] [Category D] [∀ x y : D, Unique (x ⟶ y)]
    (m : C → D) : C ⥤ D where
  obj := m
  map _ := default
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

def cellCat {C D : Cat.{0,0}} (U : ∀ x y : D, Unique (x ⟶ y)) (F G : C ⟶ D) : F ⟶ G := by
  letI (x y : D) : Unique (x ⟶ y) := U x y
  exact {
    toNatTrans := {
      app := fun _ => default
      naturality := fun _ _ _ => Subsingleton.elim _ _
    }
  }

theorem cellCat_eq {C D : Cat.{0,0}} (U : ∀ x y : D, Unique (x ⟶ y))
    {F G : C ⟶ D} (η θ : F ⟶ G) : η = θ := by
  apply Cat.Hom₂.ext
  ext x
  let u := U (F.toFunctor.obj x) (G.toFunctor.obj x)
  exact (u.uniq _).trans (u.uniq _).symm

def cellCatIso {C D : Cat.{0,0}} (U : ∀ x y : D, Unique (x ⟶ y))
    (F G : C ⟶ D) : F ≅ G :=
  ⟨cellCat U F G, cellCat U G F, cellCat_eq U _ _, cellCat_eq U _ _⟩

def pseudoBetweenChaotic (C : Node → Cat.{0,0})
    (U : ∀ a (x y : C a), Unique (x ⟶ y))
    (m : ∀ {a b : Node}, (a ⟶ b) → (C a ⟶ C b)) : Pseudofunctor Node Cat.{0,0} where
  obj := C
  map := m
  map₂ {_ b} {f g} _ := cellCat (U b) (m f) (m g)
  map₂_id := by intros; apply cellCat_eq (U _)
  map₂_comp := by intros; apply cellCat_eq (U _)
  mapId a := cellCatIso (U a) (m (𝟙 a)) (𝟙 (C a))
  mapComp {_ _ c} f g := cellCatIso (U c) _ _
  map₂_whisker_left := by intros; apply cellCat_eq (U _)
  map₂_whisker_right := by intros; apply cellCat_eq (U _)
  map₂_associator := by intros; apply cellCat_eq (U _)
  map₂_left_unitor := by intros; apply cellCat_eq (U _)
  map₂_right_unitor := by intros; apply cellCat_eq (U _)

def homPseudo (a : Node) : Pseudofunctor Node Cat.{0,0} :=
  pseudoBetweenChaotic (fun x => Cat.of (a ⟶ x)) (fun _ f g => nodeHomUnique f g)
    (fun g => (postCompose a g).toCatHom)

instance weightCategoryUnique {a x : Node} (F G : Weight ⥤ (a ⟶ x)) : Unique (F ⟶ G) where
  default := {
    app := fun _ => PUnit.unit
    naturality := by intros; rfl
  }
  uniq η := by ext b; exact Subsingleton.elim _ _

def homWeight (a : Node) : Pseudofunctor Node Cat.{0,0} :=
  pseudoBetweenChaotic (fun x => Cat.of (Weight ⥤ (a ⟶ x))) (fun _ F G => weightCategoryUnique F G)
    (fun g => (weightedPost a g).toCatHom)

theorem homPseudo_arrow_map (a : Node) {x y : Node} (g : x ⟶ y) (f : a ⟶ x) :
    ((homPseudo a).map g).toFunctor.obj f = f ≫ g := rfl

theorem homWeight_functor_map (a : Node) {x y : Node} (g : x ⟶ y) (F : Weight ⥤ (a ⟶ x)) :
    ((homWeight a).map g).toFunctor.obj F = F ⋙ postCompose a g := rfl


def discreteDomainObjects (a x : Node) : (Weight ⥤ (a ⟶ x)) ≃ (Bool → Arrow a x) where
  toFun F b := F.obj (Discrete.mk b)
  invFun f := Discrete.functor f
  left_inv F := by
    apply Discrete.functor_ext
    intro b
    rfl
  right_inv f := rfl

def tensorEquivArrow (a x : Node) : Arrow (tensorNode a) x ≃ (Bool → Arrow a x) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fun, arrow_card, arrow_card, Fintype.card_bool, tensorNode_width,
        ← pow_mul, mul_comm 2 a.width])

def tensorEquiv (a x : Node) : Arrow (tensorNode a) x ≃ (Weight ⥤ (a ⟶ x)) :=
  (tensorEquivArrow a x).trans (discreteDomainObjects a x).symm

def catIsoOfEquiv {C D : Type} [Category C] [Category D]
    [UC : ∀ x y : C, Unique (x ⟶ y)] [UD : ∀ x y : D, Unique (x ⟶ y)] (e : C ≃ D) :
    Cat.of C ≅ Cat.of D where
  hom := (betweenChaotic e).toCatHom
  inv := (betweenChaotic e.symm).toCatHom
  hom_inv_id := by
    apply Cat.ext
    exact CategoryTheory.Functor.ext (fun x : C => e.symm_apply_apply x)
      (fun X Y _ =>
        let u := UC (e.symm (e X)) (e.symm (e Y))
        (u.uniq _).trans (u.uniq _).symm)
  inv_hom_id := by
    apply Cat.ext
    exact CategoryTheory.Functor.ext (fun x : D => e.apply_symm_apply x)
      (fun X Y _ =>
        let u := UD (e (e.symm X)) (e (e.symm Y))
        (u.uniq _).trans (u.uniq _).symm)

def catIsoEquiv {C D : Cat.{0,0}} (e : C ≅ D) : C ≃ D where
  toFun := e.hom.toFunctor.obj
  invFun := e.inv.toFunctor.obj
  left_inv x := congrArg (fun G : C ⟶ C => G.toFunctor.obj x) e.hom_inv_id
  right_inv x := congrArg (fun G : D ⟶ D => G.toFunctor.obj x) e.inv_hom_id

def tensorIso (a x : Node) : (homPseudo (tensorNode a)).obj x ≅ (homWeight a).obj x := by
  letI (f g : tensorNode a ⟶ x) : Unique (f ⟶ g) := nodeHomUnique f g
  letI (F G : Weight ⥤ (a ⟶ x)) : Unique (F ⟶ G) := weightCategoryUnique F G
  exact catIsoOfEquiv (tensorEquiv a x)

abbrev homWeightUnique (a x : Node) (F G : (homWeight a).obj x) : Unique (F ⟶ G) :=
  weightCategoryUnique F G

def tensorComparison (a : Node) :
    Pseudofunctor.StrongTrans (homPseudo (tensorNode a)) (homWeight a) where
  app x := (tensorIso a x).hom
  naturality {_ y} _ := cellCatIso (homWeightUnique a y) _ _
  naturality_naturality := by intros; apply cellCat_eq (homWeightUnique a _)
  naturality_id := by intros; apply cellCat_eq (homWeightUnique a _)
  naturality_comp := by intros; apply cellCat_eq (homWeightUnique a _)

/-- A comparison pseudonatural in the candidate target, with every component an
isomorphism of categories. -/
def Represents (a b : Node) : Prop :=
  ∃ S : Pseudofunctor.StrongTrans (homPseudo b) (homWeight a), ∀ x, IsIso (S.app x)

theorem tensorNode_represents (a : Node) : Represents a (tensorNode a) :=
  ⟨tensorComparison a, fun _ => (tensorIso a _).isIso_hom⟩

theorem represents_width {a b : Node} (h : Represents a b) : b.width = 2 * a.width := by
  obtain ⟨S,hS⟩ := h
  let e := catIsoEquiv (asIso (S.app Node.small))
  have he : Arrow b Node.small ≃ (Weight ⥤ (a ⟶ Node.small)) := e
  exact from_object_card (he.trans (discreteDomainObjects a Node.small))

def forgetStrict (F : StrictPseudofunctor Node Node) : Node ⥤ Node where
  obj := F.obj
  map := F.map
  map_id := F.map_id
  map_comp := F.map_comp

theorem no_strict_tensor (F : StrictPseudofunctor Node Node) :
    ¬ ∀ a, Represents a (F.obj a) := by
  intro h
  exact no_underlying_functor (forgetStrict F) (fun a => represents_width (h a))

end OMA.PseudoTensor208009

open OMA.S_mo_208009 OMA.PseudoTensor208009 in
theorem OMA.solution : type_of% @OMA.S_mo_208009.main := by
  refine ⟨Node, nodeBicategory, nodeStrict, ?_, homPseudo, homWeight, ?_, ?_, ?_⟩
  · intro x y f g
    exact ⟨nodeHomUnique f g⟩
  · intro a
    exact ⟨⟨fun _ => rfl, fun _ => HEq.rfl⟩, ⟨fun _ => rfl, fun _ => HEq.rfl⟩⟩
  · intro a
    exact ⟨tensorNode a, tensorNode_represents a⟩
  · rintro ⟨F,hF⟩
    exact no_strict_tensor F hF
