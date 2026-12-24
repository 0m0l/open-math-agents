import OMAStatements.S_mo_331519
import Mathlib
-- Credit: @pankajarm

namespace OMA.X152W5

open OMA.S_mo_331519

inductive Code : Type
  | unit : Code
  | bool : Code
  | prod : Code → Code → Code
  deriving DecidableEq

abbrev El : Code → Type
  | Code.unit => Unit
  | Code.bool => Bool
  | Code.prod a b => El a × El b

def RHom (A B : Code) : Type := El A → El B → Prop

def RTwo {A B : Code} (f g : RHom A B) : Type := PLift (∀ x y, g x y → f x y)

instance {A B : Code} (f g : RHom A B) : Subsingleton (RTwo f g) :=
  ⟨fun a b => by cases a; cases b; rfl⟩

def rcomp {A B C : Code} (g : RHom B C) (f : RHom A B) : RHom A C :=
  fun x z => ∃ y, f x y ∧ g y z

def rid (A : Code) : RHom A A := fun x y => x = y

def rtens {A₁ A₂ B₁ B₂ : Code} (f : RHom A₁ B₁) (g : RHom A₂ B₂) :
    RHom (Code.prod A₁ A₂) (Code.prod B₁ B₂) :=
  fun x y => f x.1 y.1 ∧ g x.2 y.2

def graph {A B : Code} (F : El A → El B) : RHom A B := fun x y => F x = y

def ralpha (A B C : Code) : RHom (Code.prod (Code.prod A B) C) (Code.prod A (Code.prod B C)) :=
  graph (A := Code.prod (Code.prod A B) C) (B := Code.prod A (Code.prod B C))
    fun x => (x.1.1, (x.1.2, x.2))

def ralphaInv (A B C : Code) : RHom (Code.prod A (Code.prod B C)) (Code.prod (Code.prod A B) C) :=
  graph (A := Code.prod A (Code.prod B C)) (B := Code.prod (Code.prod A B) C)
    fun x => ((x.1, x.2.1), x.2.2)

def rlu (A : Code) : RHom (Code.prod Code.unit A) A :=
  graph (A := Code.prod Code.unit A) (B := A) fun x => x.2

def rluInv (A : Code) : RHom A (Code.prod Code.unit A) :=
  graph (A := A) (B := Code.prod Code.unit A) fun x => ((), x)

def rrho (A : Code) : RHom (Code.prod A Code.unit) A :=
  graph (A := Code.prod A Code.unit) (B := A) fun x => x.1

def rrhoInv (A : Code) : RHom A (Code.prod A Code.unit) :=
  graph (A := A) (B := Code.prod A Code.unit) fun x => (x, ())

theorem rext {A B : Code} {f g : RHom A B} (h : ∀ x y, f x y ↔ g x y) : f = g :=
  funext fun x => funext fun y => propext (h x y)

def rlw {A B C : Code} (g : RHom B C) {f₁ f₂ : RHom A B} (α : RTwo f₁ f₂) :
    RTwo (rcomp g f₁) (rcomp g f₂) :=
  ⟨fun x z ⟨y, h1, h2⟩ => ⟨y, α.down x y h1, h2⟩⟩

def RelK : MonoidalTwoCat where
  Obj := Code
  Hom := RHom
  TwoHom := RTwo
  id1 := rid
  comp1 := rcomp
  comp1_assoc := by
    intros; apply rext; intro x y; simp only [rcomp]
    exact ⟨fun ⟨b, h1, c, h2, h3⟩ => ⟨c, ⟨b, h1, h2⟩, h3⟩, fun ⟨c, ⟨b, h1, h2⟩, h3⟩ => ⟨b, h1, c, h2, h3⟩⟩
  id1_comp1 := by
    intros; apply rext; intro x y; simp only [rcomp, rid]; constructor
    · rintro ⟨b, h1, rfl⟩; exact h1
    · intro h; exact ⟨y, h, rfl⟩
  comp1_id1 := by
    intros; apply rext; intro x y; simp only [rcomp, rid]; constructor
    · rintro ⟨b, rfl, h1⟩; exact h1
    · intro h; exact ⟨x, rfl, h⟩
  id2 := fun _ => ⟨fun _ _ h => h⟩
  vcomp := fun β α => ⟨fun x y h => α.down x y (β.down x y h)⟩
  vcomp_assoc := by intros; exact Subsingleton.elim _ _
  id2_vcomp := by intros; exact Subsingleton.elim _ _
  vcomp_id2 := by intros; exact Subsingleton.elim _ _
  lwhisker := rlw
  rwhisker := fun β f => ⟨fun x z ⟨y, h1, h2⟩ => ⟨y, h1, β.down y z h2⟩⟩
  lwhisker_id2 := by intros; exact Subsingleton.elim _ _
  lwhisker_vcomp := by intros; exact Subsingleton.elim _ _
  rwhisker_id2 := by intros; exact Subsingleton.elim _ _
  rwhisker_vcomp := by intros; exact Subsingleton.elim _ _
  interchange := by intros; exact Subsingleton.elim _ _
  lwhisker_id1 := by intros; exact Subsingleton.elim _ _
  rwhisker_id1 := by intros; exact Subsingleton.elim _ _
  lwhisker_comp1 := by intros; exact Subsingleton.elim _ _
  rwhisker_comp1 := by intros; exact Subsingleton.elim _ _
  whisker_assoc := by intros; exact Subsingleton.elim _ _
  tensObj := Code.prod
  tensUnit := Code.unit
  tensHom := rtens
  tensTwo := fun α β => ⟨fun x y h => ⟨α.down _ _ h.1, β.down _ _ h.2⟩⟩
  tensHom_id1 := by
    intros; apply rext; intro x y; simp only [rtens, rid]
    rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩; simp only [Prod.mk.injEq]
  tensHom_comp1 := by
    intros; apply rext; intro x y; simp only [rtens, rcomp]; constructor
    · rintro ⟨b, ⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨b.1, h1, h3⟩, ⟨b.2, h2, h4⟩⟩
    · rintro ⟨⟨b1, h1, h3⟩, ⟨b2, h2, h4⟩⟩; exact ⟨(b1, b2), ⟨h1, h2⟩, h3, h4⟩
  tensTwo_id2 := by intros; exact Subsingleton.elim _ _
  tensTwo_vcomp := by intros; exact Subsingleton.elim _ _
  tensTwo_lwhisker := by intros; exact Subsingleton.elim _ _
  tensTwo_rwhisker := by intros; exact Subsingleton.elim _ _
  α := ralpha
  αInv := ralphaInv
  α_αInv := by
    intros; apply rext; intro x y; simp only [rcomp, ralpha, ralphaInv, graph, rid]; constructor
    · rintro ⟨b, rfl, rfl⟩; rfl
    · rintro rfl; exact ⟨_, rfl, rfl⟩
  αInv_α := by
    intros; apply rext; intro x y; simp only [rcomp, ralpha, ralphaInv, graph, rid]; constructor
    · rintro ⟨b, rfl, rfl⟩; rfl
    · rintro rfl; exact ⟨_, rfl, rfl⟩
  lu := rlu
  luInv := rluInv
  lu_luInv := by
    intros; apply rext; intro x y; simp only [rcomp, rlu, rluInv, graph, rid]; constructor
    · rintro ⟨b, rfl, rfl⟩; rfl
    · rintro rfl; exact ⟨_, rfl, rfl⟩
  luInv_lu := by
    intros; apply rext; intro x y; simp only [rcomp, rlu, rluInv, graph, rid]; constructor
    · rintro ⟨b, rfl, rfl⟩; rfl
    · rintro rfl; exact ⟨_, rfl, rfl⟩
  ρ := rrho
  ρInv := rrhoInv
  ρ_ρInv := by
    intros; apply rext; intro x y; simp only [rcomp, rrho, rrhoInv, graph, rid]; constructor
    · rintro ⟨b, rfl, rfl⟩; rfl
    · rintro rfl; exact ⟨_, rfl, rfl⟩
  ρInv_ρ := by
    intros; apply rext; intro x y; simp only [rcomp, rrho, rrhoInv, graph, rid]; constructor
    · rintro ⟨b, rfl, rfl⟩; rfl
    · rintro rfl; exact ⟨_, rfl, rfl⟩
  α_nat1 := by
    intros; apply rext; intro x y
    simp only [rcomp, ralpha, rlu, rrho, rtens, graph, rid, Prod.exists, Prod.mk.injEq]
    aesop
  α_nat2 := by intros; exact Subsingleton.elim _ _
  lu_nat1 := by
    intros; apply rext; intro x y
    simp only [rcomp, ralpha, rlu, rrho, rtens, graph, rid, Prod.exists, Prod.mk.injEq]
    aesop
  lu_nat2 := by intros; exact Subsingleton.elim _ _
  ρ_nat1 := by
    intros; apply rext; intro x y
    simp only [rcomp, ralpha, rlu, rrho, rtens, graph, rid, Prod.exists, Prod.mk.injEq]
    aesop
  ρ_nat2 := by intros; exact Subsingleton.elim _ _
  pentagon1 := by
    intros; apply rext; intro x y
    simp only [rcomp, ralpha, rlu, rrho, rtens, graph, rid, Prod.exists, Prod.mk.injEq]
    aesop
  triangle1 := by
    intros; apply rext; intro x y; simp only [rcomp, ralpha, rlu, rrho, rtens, graph, rid]
    rcases x with ⟨⟨x1, x2⟩, x3⟩; rcases y with ⟨y1, y2⟩; constructor
    · rintro ⟨b, rfl, h1, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨_, rfl, h1, h2⟩

instance relK_sub {A B : RelK.Obj} (f g : RelK.Hom A B) : Subsingleton (RelK.TwoHom f g) :=
  ⟨fun a b => by cases a; cases b; rfl⟩

def isoOfEq {A B : RelK.Obj} {f g : RelK.Hom A B} (h : f = g) : TwoIso RelK f g where
  hom := eqToTwo h
  inv := eqToTwo h.symm
  hom_inv := Subsingleton.elim _ _
  inv_hom := Subsingleton.elim _ _

def bB : RelK.Obj := Code.bool
def bU : RelK.Obj := Code.unit

def wm : RelK.Hom (RelK.tensObj bB bB) bB := fun p c => Bool.xor p.1 p.2 = c
def wΔ : RelK.Hom bB (RelK.tensObj bB bB) := fun c p => Bool.xor p.1 p.2 = c
def wu : RelK.Hom RelK.tensUnit bB := fun _ c => c = false
def wε : RelK.Hom bB RelK.tensUnit := fun c _ => c = false
def wι : RelK.Hom bU bB := fun _ c => c = false
def wmD : RelK.Hom (RelK.tensObj bU bU) bU := fun _ _ => True
def wuD : RelK.Hom RelK.tensUnit bU := fun _ _ => True

theorem wcoassoc : RelK.comp1 (RelK.α bB bB bB) (RelK.comp1 (RelK.tensHom wΔ (RelK.id1 bB)) wΔ) =
    RelK.comp1 (RelK.tensHom (RelK.id1 bB) wΔ) wΔ := by
  apply rext
  simp only [RelK, rcomp, rtens, ralpha, graph, rid, wΔ, bB, Prod.exists]
  decide

theorem wcounitL : RelK.comp1 (RelK.lu bB) (RelK.comp1 (RelK.tensHom wε (RelK.id1 bB)) wΔ) =
    RelK.id1 bB := by
  apply rext
  simp only [RelK, rcomp, rtens, rlu, graph, rid, wΔ, wε, bB, Prod.exists]
  decide

theorem wcounitR : RelK.comp1 (RelK.ρ bB) (RelK.comp1 (RelK.tensHom (RelK.id1 bB) wε) wΔ) =
    RelK.id1 bB := by
  apply rext
  simp only [RelK, rcomp, rtens, rrho, graph, rid, wΔ, wε, bB, Prod.exists]
  decide

theorem wpm : RelK.comp1 wι wmD = RelK.comp1 wm (RelK.tensHom wι wι) := by
  apply rext
  simp only [RelK, rcomp, rtens, wι, wmD, wm, bB, bU, Prod.exists]
  decide

theorem wpu : RelK.comp1 wι wuD = wu := by
  apply rext
  simp only [RelK, rcomp, wι, wuD, wu, bB, bU]
  decide

def wcoalg : PseudoCoalgebra RelK bB where
  Δ := wΔ
  ε := wε
  coassoc := isoOfEq wcoassoc
  counitL := isoOfEq wcounitL
  counitR := isoOfEq wcounitR
  pentagon := Subsingleton.elim _ _
  triangle := Subsingleton.elim _ _

def wadjΔ : Adjunction RelK wcoalg.Δ wm where
  unit := PLift.up (by
    simp only [RelK, rcomp, rid, wcoalg, wΔ, wm, bB, Prod.exists]; decide)
  counit := PLift.up (by
    simp only [RelK, rcomp, rid, wcoalg, wΔ, wm, bB, Prod.exists]; decide)
  left_triangle := Subsingleton.elim _ _
  right_triangle := Subsingleton.elim _ _

def wadjε : Adjunction RelK wcoalg.ε wu where
  unit := PLift.up (by
    simp only [RelK, rcomp, rid, wcoalg, wε, wu, bB]; decide)
  counit := PLift.up (by
    simp only [RelK, rcomp, rid, wcoalg, wε, wu, bB]; decide)
  left_triangle := Subsingleton.elim _ _
  right_triangle := Subsingleton.elim _ _

def wff : FullyFaithfulData RelK wι where
  reflect := fun {X} {f g} τ => PLift.up (fun x y hg => by
    obtain ⟨y', hf, -⟩ := PLift.down τ x false ⟨y, hg, rfl⟩
    have hy : y' = y := rfl
    exact hy ▸ hf)
  lwhisker_reflect := fun _ => Subsingleton.elim _ _
  reflect_lwhisker := fun _ => Subsingleton.elim _ _

theorem wnotsub : ¬ IsSubCoalgebra RelK wcoalg wι := by
  rintro ⟨ΔD, ⟨iso⟩⟩
  obtain ⟨d, -, h1, -⟩ := PLift.down iso.inv () ((true, true) : Bool × Bool)
    ⟨false, rfl, rfl⟩
  have h2 : true = false := h1
  exact absurd h2 (by decide)

theorem part2 : ∃ (K : MonoidalTwoCat)
      (IsContinuous : ∀ {A B : K.Obj}, K.Hom A B → Prop)
      (C D : K.Obj)
      (coalg : PseudoCoalgebra K C)
      (m : K.Hom (K.tensObj C C) C)
      (u : K.Hom K.tensUnit C)
      (_adjΔ : Adjunction K coalg.Δ m)
      (_adjε : Adjunction K coalg.ε u)
      (ι : K.Hom D C)
      (_ff : FullyFaithfulData K ι)
      (mD : K.Hom (K.tensObj D D) D)
      (uD : K.Hom K.tensUnit D)
      (_pm : TwoIso K (K.comp1 ι mD) (K.comp1 m (K.tensHom ι ι)))
      (_pu : TwoIso K (K.comp1 ι uD) u),
      ¬ IsContinuous m ∧
      ¬ IsSubCoalgebra K coalg ι ∧
      IsContinuous mD ∧
      IsContinuous uD :=
  ⟨RelK, fun {_ B} _ => B ≠ bB, bB, bU, wcoalg, wm, wu, wadjΔ, wadjε, wι, wff, wmD, wuD,
    isoOfEq wpm, isoOfEq wpu, fun h => h rfl, wnotsub, fun h => Code.noConfusion (h : Code.unit = Code.bool),
    fun h => Code.noConfusion (h : Code.unit = Code.bool)⟩

end OMA.X152W5


namespace OMA.X152W5

open OMA.S_mo_331519

section heqcalc

variable {K : MonoidalTwoCat}

theorem eqToTwo_heq {A B : K.Obj} {f g : K.Hom A B} (h : f = g) :
    HEq (eqToTwo h) (K.id2 f) := by subst h; rfl

theorem vcomp_heq {A B : K.Obj} {f g h f' g' h' : K.Hom A B}
    {β : K.TwoHom g h} {α : K.TwoHom f g} {β' : K.TwoHom g' h'} {α' : K.TwoHom f' g'}
    (hf : f = f') (hg : g = g') (hh : h = h') (hβ : HEq β β') (hα : HEq α α') :
    HEq (K.vcomp β α) (K.vcomp β' α') := by
  subst hf hg hh; cases eq_of_heq hβ; cases eq_of_heq hα; rfl

theorem lwhisker_heq {A B C : K.Obj} {g g' : K.Hom B C} {f₁ f₂ f₁' f₂' : K.Hom A B}
    {α : K.TwoHom f₁ f₂} {α' : K.TwoHom f₁' f₂'}
    (hg : g = g') (h1 : f₁ = f₁') (h2 : f₂ = f₂') (hα : HEq α α') :
    HEq (K.lwhisker g α) (K.lwhisker g' α') := by
  subst hg h1 h2; cases eq_of_heq hα; rfl

theorem rwhisker_heq {A B C : K.Obj} {g₁ g₂ g₁' g₂' : K.Hom B C} {f f' : K.Hom A B}
    {β : K.TwoHom g₁ g₂} {β' : K.TwoHom g₁' g₂'}
    (h1 : g₁ = g₁') (h2 : g₂ = g₂') (hf : f = f') (hβ : HEq β β') :
    HEq (K.rwhisker β f) (K.rwhisker β' f') := by
  subst h1 h2 hf; cases eq_of_heq hβ; rfl

theorem tensTwo_heq {A₁ A₂ B₁ B₂ : K.Obj} {f₁ g₁ f₁' g₁' : K.Hom A₁ B₁}
    {f₂ g₂ f₂' g₂' : K.Hom A₂ B₂}
    {α : K.TwoHom f₁ g₁} {β : K.TwoHom f₂ g₂} {α' : K.TwoHom f₁' g₁'} {β' : K.TwoHom f₂' g₂'}
    (h1 : f₁ = f₁') (h2 : g₁ = g₁') (h3 : f₂ = f₂') (h4 : g₂ = g₂')
    (hα : HEq α α') (hβ : HEq β β') :
    HEq (K.tensTwo α β) (K.tensTwo α' β') := by
  subst h1 h2 h3 h4; cases eq_of_heq hα; cases eq_of_heq hβ; rfl

/-- Cast-free squares: from an equation with casts on both sides, get an `HEq`. -/
theorem heq_of_sq {A B : K.Obj} {f f' g g' : K.Hom A B} {X : K.TwoHom f g}
    {Y : K.TwoHom f' g'} (hf : f = f') (hg : g = g')
    (e : K.vcomp (eqToTwo hg) X = K.vcomp Y (eqToTwo hf)) : HEq X Y := by
  subst hf hg
  have e' : X = Y := by
    simpa only [eqToTwo, K.id2_vcomp, K.vcomp_id2] using e
  rw [e']

theorem vcomp_eqToTwo_heq {A B : K.Obj} {f g h : K.Hom A B} (e : g = h) (X : K.TwoHom f g) :
    HEq (K.vcomp (eqToTwo e) X) X := by subst e; simp only [eqToTwo, K.id2_vcomp]; rfl

theorem eqToTwo_vcomp_heq {A B : K.Obj} {f g h : K.Hom A B} (e : f = g) (X : K.TwoHom g h) :
    HEq (K.vcomp X (eqToTwo e)) X := by subst e; simp only [eqToTwo, K.vcomp_id2]; rfl

/-! Cast-free forms of the structural axioms. -/

theorem lwhisker_comp1_heq {A B C D : K.Obj} (h : K.Hom C D) (g : K.Hom B C) {f₁ f₂ : K.Hom A B}
    (α : K.TwoHom f₁ f₂) :
    HEq (K.lwhisker (K.comp1 h g) α) (K.lwhisker h (K.lwhisker g α)) :=
  heq_of_sq (K.comp1_assoc h g f₁) (K.comp1_assoc h g f₂) (K.lwhisker_comp1 h g α)

theorem rwhisker_comp1_heq {A B C D : K.Obj} {h₁ h₂ : K.Hom C D} (γ : K.TwoHom h₁ h₂)
    (g : K.Hom B C) (f : K.Hom A B) :
    HEq (K.rwhisker (K.rwhisker γ g) f) (K.rwhisker γ (K.comp1 g f)) :=
  heq_of_sq (K.comp1_assoc h₁ g f) (K.comp1_assoc h₂ g f) (K.rwhisker_comp1 γ g f)

theorem whisker_assoc_heq {A B C D : K.Obj} (h : K.Hom C D) {g₁ g₂ : K.Hom B C}
    (β : K.TwoHom g₁ g₂) (f : K.Hom A B) :
    HEq (K.rwhisker (K.lwhisker h β) f) (K.lwhisker h (K.rwhisker β f)) :=
  heq_of_sq (K.comp1_assoc h g₁ f) (K.comp1_assoc h g₂ f) (K.whisker_assoc h β f)

theorem lwhisker_id1_heq {A B : K.Obj} {f₁ f₂ : K.Hom A B} (α : K.TwoHom f₁ f₂) :
    HEq (K.lwhisker (K.id1 B) α) α :=
  heq_of_sq (K.id1_comp1 f₁) (K.id1_comp1 f₂) (K.lwhisker_id1 α)

theorem rwhisker_id1_heq {A B : K.Obj} {g₁ g₂ : K.Hom A B} (β : K.TwoHom g₁ g₂) :
    HEq (K.rwhisker β (K.id1 A)) β :=
  heq_of_sq (K.comp1_id1 g₁) (K.comp1_id1 g₂) (K.rwhisker_id1 β)

theorem tensTwo_lwhisker_heq {A₁ B₁ C₁ A₂ B₂ C₂ : K.Obj}
    (g₁ : K.Hom B₁ C₁) {f₁ f₁' : K.Hom A₁ B₁} (α₁ : K.TwoHom f₁ f₁')
    (g₂ : K.Hom B₂ C₂) {f₂ f₂' : K.Hom A₂ B₂} (α₂ : K.TwoHom f₂ f₂') :
    HEq (K.lwhisker (K.tensHom g₁ g₂) (K.tensTwo α₁ α₂))
      (K.tensTwo (K.lwhisker g₁ α₁) (K.lwhisker g₂ α₂)) :=
  heq_of_sq (K.tensHom_comp1 g₁ f₁ g₂ f₂) (K.tensHom_comp1 g₁ f₁' g₂ f₂')
    (K.tensTwo_lwhisker g₁ α₁ g₂ α₂)

theorem tensTwo_rwhisker_heq {A₁ B₁ C₁ A₂ B₂ C₂ : K.Obj}
    {g₁ g₁' : K.Hom B₁ C₁} (β₁ : K.TwoHom g₁ g₁') (f₁ : K.Hom A₁ B₁)
    {g₂ g₂' : K.Hom B₂ C₂} (β₂ : K.TwoHom g₂ g₂') (f₂ : K.Hom A₂ B₂) :
    HEq (K.rwhisker (K.tensTwo β₁ β₂) (K.tensHom f₁ f₂))
      (K.tensTwo (K.rwhisker β₁ f₁) (K.rwhisker β₂ f₂)) :=
  heq_of_sq (K.tensHom_comp1 g₁ f₁ g₂ f₂) (K.tensHom_comp1 g₁' f₁ g₂' f₂)
    (K.tensTwo_rwhisker β₁ f₁ β₂ f₂)

theorem α_nat2_heq {A B C A' B' C' : K.Obj} {f₁ f₂ : K.Hom A A'} {g₁ g₂ : K.Hom B B'}
    {h₁ h₂ : K.Hom C C'} (σ : K.TwoHom f₁ f₂) (τ : K.TwoHom g₁ g₂) (υ : K.TwoHom h₁ h₂) :
    HEq (K.lwhisker (K.α A' B' C') (K.tensTwo (K.tensTwo σ τ) υ))
      (K.rwhisker (K.tensTwo σ (K.tensTwo τ υ)) (K.α A B C)) :=
  heq_of_sq (K.α_nat1 f₁ g₁ h₁) (K.α_nat1 f₂ g₂ h₂) (K.α_nat2 σ τ υ)

theorem lu_nat2_heq {A B : K.Obj} {f₁ f₂ : K.Hom A B} (σ : K.TwoHom f₁ f₂) :
    HEq (K.lwhisker (K.lu B) (K.tensTwo (K.id2 (K.id1 K.tensUnit)) σ))
      (K.rwhisker σ (K.lu A)) :=
  heq_of_sq (K.lu_nat1 f₁) (K.lu_nat1 f₂) (K.lu_nat2 σ)

theorem ρ_nat2_heq {A B : K.Obj} {f₁ f₂ : K.Hom A B} (σ : K.TwoHom f₁ f₂) :
    HEq (K.lwhisker (K.ρ B) (K.tensTwo σ (K.id2 (K.id1 K.tensUnit))))
      (K.rwhisker σ (K.ρ A)) :=
  heq_of_sq (K.ρ_nat1 f₁) (K.ρ_nat1 f₂) (K.ρ_nat2 σ)

end heqcalc

section cells

variable {K : MonoidalTwoCat}

/-- A 2-cell packaged with its boundary. -/
abbrev Cell (K : MonoidalTwoCat) (A B : K.Obj) : Type :=
  Σ p : K.Hom A B × K.Hom A B, K.TwoHom p.1 p.2

abbrev Cell.mk' {A B : K.Obj} {f g : K.Hom A B} (α : K.TwoHom f g) : Cell K A B := ⟨(f, g), α⟩

abbrev Cell.src {A B : K.Obj} (c : Cell K A B) : K.Hom A B := c.1.1
abbrev Cell.tgt {A B : K.Obj} (c : Cell K A B) : K.Hom A B := c.1.2

open Classical in
noncomputable def VV {A B : K.Obj} (b a : Cell K A B) : Cell K A B :=
  if h : a.1.2 = b.1.1 then ⟨(a.1.1, b.1.2), K.vcomp b.2 (K.vcomp (eqToTwo h) a.2)⟩ else a

abbrev ID {A B : K.Obj} (f : K.Hom A B) : Cell K A B := Cell.mk' (K.id2 f)

abbrev LW {A B C : K.Obj} (g : K.Hom B C) (c : Cell K A B) : Cell K A C :=
  ⟨(K.comp1 g c.1.1, K.comp1 g c.1.2), K.lwhisker g c.2⟩

abbrev RW {A B C : K.Obj} (c : Cell K B C) (f : K.Hom A B) : Cell K A C :=
  ⟨(K.comp1 c.1.1 f, K.comp1 c.1.2 f), K.rwhisker c.2 f⟩

abbrev TT {A₁ A₂ B₁ B₂ : K.Obj} (c : Cell K A₁ B₁) (d : Cell K A₂ B₂) :
    Cell K (K.tensObj A₁ A₂) (K.tensObj B₁ B₂) :=
  ⟨(K.tensHom c.1.1 d.1.1, K.tensHom c.1.2 d.1.2), K.tensTwo c.2 d.2⟩

@[simp] theorem src_mk {A B : K.Obj} {f g : K.Hom A B} (α : K.TwoHom f g) :
    (Cell.mk' α).src = f := rfl
@[simp] theorem tgt_mk {A B : K.Obj} {f g : K.Hom A B} (α : K.TwoHom f g) :
    (Cell.mk' α).tgt = g := rfl
@[simp] theorem src_ID {A B : K.Obj} (f : K.Hom A B) : (ID f).src = f := rfl
@[simp] theorem tgt_ID {A B : K.Obj} (f : K.Hom A B) : (ID f).tgt = f := rfl
@[simp] theorem src_LW {A B C : K.Obj} (g : K.Hom B C) (c : Cell K A B) :
    (LW g c).src = K.comp1 g c.src := rfl
@[simp] theorem tgt_LW {A B C : K.Obj} (g : K.Hom B C) (c : Cell K A B) :
    (LW g c).tgt = K.comp1 g c.tgt := rfl
@[simp] theorem src_RW {A B C : K.Obj} (c : Cell K B C) (f : K.Hom A B) :
    (RW c f).src = K.comp1 c.src f := rfl
@[simp] theorem tgt_RW {A B C : K.Obj} (c : Cell K B C) (f : K.Hom A B) :
    (RW c f).tgt = K.comp1 c.tgt f := rfl
@[simp] theorem src_TT {A₁ A₂ B₁ B₂ : K.Obj} (c : Cell K A₁ B₁) (d : Cell K A₂ B₂) :
    (TT c d).src = K.tensHom c.src d.src := rfl
@[simp] theorem tgt_TT {A₁ A₂ B₁ B₂ : K.Obj} (c : Cell K A₁ B₁) (d : Cell K A₂ B₂) :
    (TT c d).tgt = K.tensHom c.tgt d.tgt := rfl
@[simp] theorem src_VV {A B : K.Obj} (b a : Cell K A B) : (VV b a).src = a.src := by
  unfold VV; split <;> rfl
@[simp] theorem tgt_VV {A B : K.Obj} {b a : Cell K A B} (h : a.tgt = b.src) : (VV b a).tgt = b.tgt := by
  have h' : a.1.2 = b.1.1 := h
  unfold VV; rw [dif_pos h']

theorem mk_inj {A B : K.Obj} {f g : K.Hom A B} {α β : K.TwoHom f g}
    (h : Cell.mk' α = Cell.mk' β) : α = β :=
  eq_of_heq (Sigma.mk.inj h).2

theorem mk_heq {A B : K.Obj} {f g f' g' : K.Hom A B} {α : K.TwoHom f g} {β : K.TwoHom f' g'}
    (hf : f = f') (hg : g = g') (h : HEq α β) : Cell.mk' α = Cell.mk' β := by
  subst hf hg; cases eq_of_heq h; rfl

theorem cell_ext {A B : K.Obj} (c : Cell K A B) : c = Cell.mk' c.2 := rfl

theorem mk_vcomp {A B : K.Obj} {f g h : K.Hom A B} (β : K.TwoHom g h) (α : K.TwoHom f g) :
    Cell.mk' (K.vcomp β α) = VV (Cell.mk' β) (Cell.mk' α) := by
  unfold VV; rw [dif_pos (show (Cell.mk' α).1.2 = (Cell.mk' β).1.1 from rfl)]
  show _ = Cell.mk' (K.vcomp β (K.vcomp (K.id2 g) α))
  rw [K.id2_vcomp]

theorem mk_eqToTwo {A B : K.Obj} {f g : K.Hom A B} (h : f = g) :
    Cell.mk' (eqToTwo h) = ID f := by subst h; rfl

theorem mk_id2 {A B : K.Obj} (f : K.Hom A B) : Cell.mk' (K.id2 f) = ID f := rfl

theorem mk_lwhisker {A B C : K.Obj} (g : K.Hom B C) {f₁ f₂ : K.Hom A B} (α : K.TwoHom f₁ f₂) :
    Cell.mk' (K.lwhisker g α) = LW g (Cell.mk' α) := rfl

theorem mk_rwhisker {A B C : K.Obj} {g₁ g₂ : K.Hom B C} (β : K.TwoHom g₁ g₂) (f : K.Hom A B) :
    Cell.mk' (K.rwhisker β f) = RW (Cell.mk' β) f := rfl

theorem mk_tensTwo {A₁ A₂ B₁ B₂ : K.Obj} {f₁ g₁ : K.Hom A₁ B₁} {f₂ g₂ : K.Hom A₂ B₂}
    (α : K.TwoHom f₁ g₁) (β : K.TwoHom f₂ g₂) :
    Cell.mk' (K.tensTwo α β) = TT (Cell.mk' α) (Cell.mk' β) := rfl

/-- Composition of cells with matching boundaries, in terms of the underlying 2-cells. -/
theorem VV_mk {A B : K.Obj} {f g g' h : K.Hom A B} (β : K.TwoHom g' h) (α : K.TwoHom f g)
    (e : g = g') : VV (Cell.mk' β) (Cell.mk' α) = Cell.mk' (K.vcomp β (K.vcomp (eqToTwo e) α)) := by
  subst e; rw [mk_vcomp]; congr 1; simp only [eqToTwo]; rw [K.id2_vcomp]

theorem VV_assoc {A B : K.Obj} (c b a : Cell K A B) (h1 : a.tgt = b.src) (h2 : b.tgt = c.src) :
    VV (VV c b) a = VV c (VV b a) := by
  obtain ⟨⟨f₁, f₂⟩, x⟩ := a
  obtain ⟨⟨g₁, g₂⟩, y⟩ := b
  obtain ⟨⟨k₁, k₂⟩, z⟩ := c
  simp only [Cell.src, Cell.tgt] at h1 h2
  subst h1 h2
  simp only [← Cell.mk'.eq_def, ← mk_vcomp, K.vcomp_assoc]

theorem VV_ID_left {A B : K.Obj} (a : Cell K A B) (f : K.Hom A B) (h : a.tgt = f) :
    VV (ID f) a = a := by
  obtain ⟨⟨f₁, f₂⟩, x⟩ := a
  simp only [Cell.tgt] at h; subst h
  simp only [← Cell.mk'.eq_def, ID, ← mk_vcomp, K.id2_vcomp]

theorem VV_ID_right {A B : K.Obj} (b : Cell K A B) (f : K.Hom A B) (h : f = b.src) :
    VV b (ID f) = b := by
  obtain ⟨⟨f₁, f₂⟩, x⟩ := b
  simp only [Cell.src] at h; subst h
  simp only [← Cell.mk'.eq_def, ID, ← mk_vcomp, K.vcomp_id2]

theorem LW_VV {A B C : K.Obj} (g : K.Hom B C) (b a : Cell K A B) (h : a.tgt = b.src) :
    LW g (VV b a) = VV (LW g b) (LW g a) := by
  obtain ⟨⟨f₁, f₂⟩, x⟩ := a
  obtain ⟨⟨g₁, g₂⟩, y⟩ := b
  simp only [Cell.src, Cell.tgt] at h; subst h
  simp only [← Cell.mk'.eq_def, ← mk_vcomp, ← mk_lwhisker, K.lwhisker_vcomp]

theorem RW_VV {A B C : K.Obj} (b a : Cell K B C) (f : K.Hom A B) (h : a.tgt = b.src) :
    RW (VV b a) f = VV (RW b f) (RW a f) := by
  obtain ⟨⟨f₁, f₂⟩, x⟩ := a
  obtain ⟨⟨g₁, g₂⟩, y⟩ := b
  simp only [Cell.src, Cell.tgt] at h; subst h
  simp only [← Cell.mk'.eq_def, ← mk_vcomp, ← mk_rwhisker, K.rwhisker_vcomp]

theorem TT_VV {A₁ A₂ B₁ B₂ : K.Obj} (b a : Cell K A₁ B₁) (d c : Cell K A₂ B₂)
    (h : a.tgt = b.src) (h' : c.tgt = d.src) :
    TT (VV b a) (VV d c) = VV (TT b d) (TT a c) := by
  obtain ⟨⟨f₁, f₂⟩, x⟩ := a
  obtain ⟨⟨g₁, g₂⟩, y⟩ := b
  obtain ⟨⟨f₁', f₂'⟩, x'⟩ := c
  obtain ⟨⟨g₁', g₂'⟩, y'⟩ := d
  simp only [Cell.src, Cell.tgt] at h h'; subst h h'
  simp only [← Cell.mk'.eq_def, ← mk_vcomp, ← mk_tensTwo, K.tensTwo_vcomp]

theorem LW_ID {A B C : K.Obj} (g : K.Hom B C) (f : K.Hom A B) : LW g (ID f) = ID (K.comp1 g f) := by
  simp only [ID, ← mk_lwhisker, K.lwhisker_id2]

theorem RW_ID {A B C : K.Obj} (g : K.Hom B C) (f : K.Hom A B) : RW (ID g) f = ID (K.comp1 g f) := by
  simp only [ID, ← mk_rwhisker, K.rwhisker_id2]

theorem TT_ID {A₁ A₂ B₁ B₂ : K.Obj} (f : K.Hom A₁ B₁) (g : K.Hom A₂ B₂) :
    TT (ID f) (ID g) = ID (K.tensHom f g) := by
  simp only [ID, ← mk_tensTwo, K.tensTwo_id2]

theorem LW_LW {A B C D : K.Obj} (h : K.Hom C D) (g : K.Hom B C) (c : Cell K A B) :
    LW h (LW g c) = LW (K.comp1 h g) c := by
  obtain ⟨⟨f₁, f₂⟩, x⟩ := c
  exact (mk_heq (K.comp1_assoc h g f₁) (K.comp1_assoc h g f₂) (lwhisker_comp1_heq h g x)).symm

theorem RW_RW {A B C D : K.Obj} (c : Cell K C D) (g : K.Hom B C) (f : K.Hom A B) :
    RW (RW c g) f = RW c (K.comp1 g f) := by
  obtain ⟨⟨f₁, f₂⟩, x⟩ := c
  exact (mk_heq (K.comp1_assoc f₁ g f) (K.comp1_assoc f₂ g f) (rwhisker_comp1_heq x g f))

theorem RW_LW {A B C D : K.Obj} (h : K.Hom C D) (c : Cell K B C) (f : K.Hom A B) :
    RW (LW h c) f = LW h (RW c f) := by
  obtain ⟨⟨f₁, f₂⟩, x⟩ := c
  exact (mk_heq (K.comp1_assoc h f₁ f) (K.comp1_assoc h f₂ f) (whisker_assoc_heq h x f))

theorem LW_id1 {A B : K.Obj} (c : Cell K A B) : LW (K.id1 B) c = c := by
  obtain ⟨⟨f₁, f₂⟩, x⟩ := c
  exact (mk_heq (K.id1_comp1 f₁) (K.id1_comp1 f₂) (lwhisker_id1_heq x))

theorem RW_id1 {A B : K.Obj} (c : Cell K A B) : RW c (K.id1 A) = c := by
  obtain ⟨⟨f₁, f₂⟩, x⟩ := c
  exact (mk_heq (K.comp1_id1 f₁) (K.comp1_id1 f₂) (rwhisker_id1_heq x))

theorem interchange_cell {A B C : K.Obj} (β : Cell K B C) (α : Cell K A B) :
    VV (LW β.tgt α) (RW β α.src) = VV (RW β α.tgt) (LW β.src α) := by
  obtain ⟨⟨f₁, f₂⟩, x⟩ := α
  obtain ⟨⟨g₁, g₂⟩, y⟩ := β
  simp only [Cell.src, Cell.tgt, ← Cell.mk'.eq_def, ← mk_vcomp, ← mk_lwhisker, ← mk_rwhisker,
    K.interchange]

theorem LW_TT {A₁ B₁ C₁ A₂ B₂ C₂ : K.Obj} (g₁ : K.Hom B₁ C₁) (g₂ : K.Hom B₂ C₂)
    (a : Cell K A₁ B₁) (b : Cell K A₂ B₂) :
    LW (K.tensHom g₁ g₂) (TT a b) = TT (LW g₁ a) (LW g₂ b) := by
  obtain ⟨⟨f₁, f₂⟩, x⟩ := a
  obtain ⟨⟨k₁, k₂⟩, y⟩ := b
  exact mk_heq (K.tensHom_comp1 _ _ _ _) (K.tensHom_comp1 _ _ _ _) (tensTwo_lwhisker_heq g₁ x g₂ y)

theorem RW_TT {A₁ B₁ C₁ A₂ B₂ C₂ : K.Obj} (a : Cell K B₁ C₁) (b : Cell K B₂ C₂)
    (f₁ : K.Hom A₁ B₁) (f₂ : K.Hom A₂ B₂) :
    RW (TT a b) (K.tensHom f₁ f₂) = TT (RW a f₁) (RW b f₂) := by
  obtain ⟨⟨g₁, g₂⟩, x⟩ := a
  obtain ⟨⟨k₁, k₂⟩, y⟩ := b
  exact mk_heq (K.tensHom_comp1 _ _ _ _) (K.tensHom_comp1 _ _ _ _) (tensTwo_rwhisker_heq x f₁ y f₂)

theorem α_nat_cell {A B C A' B' C' : K.Obj} (a : Cell K A A') (b : Cell K B B') (c : Cell K C C') :
    LW (K.α A' B' C') (TT (TT a b) c) = RW (TT a (TT b c)) (K.α A B C) := by
  obtain ⟨⟨f₁, f₂⟩, x⟩ := a
  obtain ⟨⟨g₁, g₂⟩, y⟩ := b
  obtain ⟨⟨h₁, h₂⟩, z⟩ := c
  exact mk_heq (K.α_nat1 _ _ _) (K.α_nat1 _ _ _) (α_nat2_heq x y z)

theorem lu_nat_cell {A B : K.Obj} (a : Cell K A B) :
    LW (K.lu B) (TT (ID (K.id1 K.tensUnit)) a) = RW a (K.lu A) := by
  obtain ⟨⟨f₁, f₂⟩, x⟩ := a
  exact mk_heq (K.lu_nat1 _) (K.lu_nat1 _) (lu_nat2_heq x)

theorem ρ_nat_cell {A B : K.Obj} (a : Cell K A B) :
    LW (K.ρ B) (TT a (ID (K.id1 K.tensUnit))) = RW a (K.ρ A) := by
  obtain ⟨⟨f₁, f₂⟩, x⟩ := a
  exact mk_heq (K.ρ_nat1 _) (K.ρ_nat1 _) (ρ_nat2_heq x)

theorem ID_congr {A B : K.Obj} {f g : K.Hom A B} (h : f = g) : ID f = ID g := by rw [h]

theorem xch {A B C : K.Obj} (β : Cell K B C) (α : Cell K A B) {g₁ g₂ : K.Hom B C}
    {f₁ f₂ : K.Hom A B} (h1 : β.src = g₁) (h2 : β.tgt = g₂) (h3 : α.src = f₁) (h4 : α.tgt = f₂) :
    VV (LW g₂ α) (RW β f₁) = VV (RW β f₂) (LW g₁ α) := by
  subst h1 h2 h3 h4; exact interchange_cell β α

theorem xch' {A B C : K.Obj} (β : Cell K B C) (α : Cell K A B) {g₁ g₂ : K.Hom B C}
    {f₁ f₂ : K.Hom A B} (r : Cell K A C) (h1 : β.src = g₁) (h2 : β.tgt = g₂) (h3 : α.src = f₁)
    (h4 : α.tgt = f₂) (hr : r.tgt = K.comp1 g₁ f₁) :
    VV (LW g₂ α) (VV (RW β f₁) r) = VV (RW β f₂) (VV (LW g₁ α) r) := by
  subst h1 h2 h3 h4
  rw [← VV_assoc, ← VV_assoc, xch β α rfl rfl rfl rfl] <;> simp [hr]

/-- slide an outer unit-like cell past an inner cell -/
theorem slideη {A B : K.Obj} (η : Cell K B B) (x : Cell K A B) (r : Cell K A B)
    {P : K.Hom B B} {f₁ f₂ : K.Hom A B}
    (h1 : η.src = K.id1 B) (h2 : η.tgt = P) (h3 : x.src = f₁) (h4 : x.tgt = f₂)
    (hr : r.tgt = f₁) :
    VV (RW η f₂) (VV x r) = VV (LW P x) (VV (RW η f₁) r) := by
  rw [xch' η x r h1 h2 h3 h4 (by rw [hr, K.id1_comp1]), LW_id1]

theorem slideε {A B : K.Obj} (ε : Cell K B B) (x : Cell K A B) (r : Cell K A B)
    {Q : K.Hom B B} {f₁ f₂ : K.Hom A B}
    (h1 : ε.src = Q) (h2 : ε.tgt = K.id1 B) (h3 : x.src = f₁) (h4 : x.tgt = f₂)
    (hr : r.tgt = K.comp1 Q f₁) :
    VV (RW ε f₂) (VV (LW Q x) r) = VV x (VV (RW ε f₁) r) := by
  rw [← xch' ε x r h1 h2 h3 h4 hr, LW_id1]

theorem slideη' {A B C : K.Obj} (x : Cell K B C) (η : Cell K B B) (r : Cell K B C)
    {P : K.Hom B B} {g₁ g₂ : K.Hom B C}
    (h1 : x.src = g₁) (h2 : x.tgt = g₂) (h3 : η.src = K.id1 B) (h4 : η.tgt = P)
    (hr : r.tgt = g₁) :
    VV (LW g₂ η) (VV x r) = VV (RW x P) (VV (LW g₁ η) r) := by
  have := xch' x η r h1 h2 h3 h4 (by rw [hr, K.comp1_id1])
  rw [RW_id1] at this; exact this

theorem slideε' {A B C : K.Obj} (x : Cell K B C) (ε : Cell K B B) (r : Cell K B C)
    {Q : K.Hom B B} {g₁ g₂ : K.Hom B C}
    (h1 : x.src = g₁) (h2 : x.tgt = g₂) (h3 : ε.src = Q) (h4 : ε.tgt = K.id1 B)
    (hr : r.tgt = K.comp1 g₁ Q) :
    VV (LW g₂ ε) (VV (RW x Q) r) = VV x (VV (LW g₁ ε) r) := by
  have := xch' x ε r h1 h2 h3 h4 hr
  rw [RW_id1] at this; exact this

/-- whiskered cell `P ∘ c ∘ Q` -/
abbrev W {A B C D : K.Obj} (P : K.Hom C D) (c : Cell K B C) (Q : K.Hom A B) : Cell K A D :=
  LW P (RW c Q)

@[simp] theorem src_W {A B C D : K.Obj} (P : K.Hom C D) (c : Cell K B C) (Q : K.Hom A B) :
    (W P c Q).src = K.comp1 P (K.comp1 c.src Q) := rfl
@[simp] theorem tgt_W {A B C D : K.Obj} (P : K.Hom C D) (c : Cell K B C) (Q : K.Hom A B) :
    (W P c Q).tgt = K.comp1 P (K.comp1 c.tgt Q) := rfl

theorem xchW {Z A B C D E : K.Obj} (P : K.Hom D E) (c : Cell K C D) (M : K.Hom B C)
    (d : Cell K A B) (Q : K.Hom Z A) (r : Cell K Z E)
    {X1 X4 : K.Hom B E} {X2 X3 : K.Hom Z C}
    (h1 : X1 = K.comp1 P (K.comp1 c.tgt M)) (h2 : X2 = K.comp1 M (K.comp1 d.src Q))
    (h3 : X3 = K.comp1 M (K.comp1 d.tgt Q)) (h4 : X4 = K.comp1 P (K.comp1 c.src M))
    (hr : r.tgt = K.comp1 P (K.comp1 c.src X2)) :
    VV (W X1 d Q) (VV (W P c X2) r) = VV (W P c X3) (VV (W X4 d Q) r) := by
  subst h1 h2 h3 h4
  have := xch' (LW P c) (LW M (RW d Q)) r rfl rfl rfl rfl (by rw [hr]; simp [K.comp1_assoc])
  unfold W
  simp only [RW_LW, LW_LW, K.comp1_assoc, src_LW, tgt_LW, src_RW, tgt_RW] at this ⊢
  exact this

theorem xchW0 {Z A B C D E : K.Obj} (P : K.Hom D E) (c : Cell K C D) (M : K.Hom B C)
    (d : Cell K A B) (Q : K.Hom Z A)
    {X1 X4 : K.Hom B E} {X2 X3 : K.Hom Z C}
    (h1 : X1 = K.comp1 P (K.comp1 c.tgt M)) (h2 : X2 = K.comp1 M (K.comp1 d.src Q))
    (h3 : X3 = K.comp1 M (K.comp1 d.tgt Q)) (h4 : X4 = K.comp1 P (K.comp1 c.src M)) :
    VV (W X1 d Q) (W P c X2) = VV (W P c X3) (W X4 d Q) := by
  have := xchW P c M d Q (ID (K.comp1 P (K.comp1 c.src X2))) h1 h2 h3 h4 rfl
  rw [VV_ID_right (W P c X2) (K.comp1 P (K.comp1 c.src X2)) rfl,
    VV_ID_right (W X4 d Q) (K.comp1 P (K.comp1 c.src X2))
      (by subst h1 h2 h3 h4; simp [K.comp1_assoc])] at this
  exact this

theorem VV_W {A B C D : K.Obj} (P : K.Hom C D) (c c' : Cell K B C) (Q : K.Hom A B)
    (h : c'.tgt = c.src) : VV (W P c Q) (W P c' Q) = W P (VV c c') Q := by
  unfold W; rw [RW_VV _ _ _ h, LW_VV _ _ _ (by simp [h])]

theorem VV_W' {A B C D : K.Obj} (P : K.Hom C D) (c c' : Cell K B C) (Q : K.Hom A B)
    (r : Cell K A D) (h : c'.tgt = c.src) (hr : r.tgt = K.comp1 P (K.comp1 c'.src Q)) :
    VV (W P c Q) (VV (W P c' Q) r) = VV (W P (VV c c') Q) r := by
  rw [← VV_W P c c' Q h, VV_assoc _ _ _ (by simp [hr]) (by simp [h])]

theorem W_ID {A B C D : K.Obj} (P : K.Hom C D) (f : K.Hom B C) (Q : K.Hom A B) :
    W P (ID f) Q = ID (K.comp1 P (K.comp1 f Q)) := by
  unfold W; rw [RW_ID, LW_ID]

theorem W_id {A B : K.Obj} (c : Cell K A B) : W (K.id1 B) c (K.id1 A) = c := by
  unfold W; rw [RW_id1, LW_id1]

end cells

section adj

variable {K : MonoidalTwoCat}

/-- An adjunction in cell form. -/
structure CA (K : MonoidalTwoCat) (A B : K.Obj) where
  L : K.Hom A B
  R : K.Hom B A
  η : Cell K A A
  ε : Cell K B B
  η_src : η.src = K.id1 A
  η_tgt : η.tgt = K.comp1 R L
  ε_src : ε.src = K.comp1 L R
  ε_tgt : ε.tgt = K.id1 B
  tri1 : VV (RW ε L) (LW L η) = ID L
  tri2 : VV (LW R ε) (RW η R) = ID R

@[simp] theorem CA.η_src' {A B : K.Obj} (a : CA K A B) : a.η.src = K.id1 A := a.η_src
@[simp] theorem CA.η_tgt' {A B : K.Obj} (a : CA K A B) : a.η.tgt = K.comp1 a.R a.L := a.η_tgt
@[simp] theorem CA.ε_src' {A B : K.Obj} (a : CA K A B) : a.ε.src = K.comp1 a.L a.R := a.ε_src
@[simp] theorem CA.ε_tgt' {A B : K.Obj} (a : CA K A B) : a.ε.tgt = K.id1 B := a.ε_tgt

/-- The mate of a cell `σ : a1.L ⇒ a2.L`, a cell `a2.R ⇒ a1.R`. -/
noncomputable def mate {A B : K.Obj} (a1 a2 : CA K A B) (σ : Cell K A B) : Cell K B A :=
  VV (W a1.R a2.ε (K.id1 B)) (VV (W a1.R σ a2.R) (W (K.id1 A) a1.η a2.R))

theorem W_RW {A B C D E : K.Obj} (P : K.Hom D E) (c : Cell K C D) (X : K.Hom B C)
    (Q : K.Hom A B) : W P (RW c X) Q = W P c (K.comp1 X Q) := by
  unfold W; rw [RW_RW]

theorem W_LW {A B C D E : K.Obj} (P : K.Hom D E) (X : K.Hom C D) (c : Cell K B C)
    (Q : K.Hom A B) : W P (LW X c) Q = W (K.comp1 P X) c Q := by
  unfold W; rw [RW_LW, LW_LW]

theorem W_congr {A B C D : K.Obj} {P P' : K.Hom C D} (c : Cell K B C) {Q Q' : K.Hom A B}
    (hP : P = P') (hQ : Q = Q') : W P c Q = W P' c Q' := by rw [hP, hQ]

theorem mate_VV {A B : K.Obj} (a1 a2 a3 : CA K A B) (σ τ : Cell K A B)
    (hσs : σ.src = a1.L) (hσt : σ.tgt = a2.L) (hτs : τ.src = a2.L) (hτt : τ.tgt = a3.L) :
    mate a1 a3 (VV τ σ) = VV (mate a1 a2 σ) (mate a2 a3 τ) := by
  have e1 := a1.η_src; have e2 := a1.η_tgt; have e3 := a2.η_src; have e4 := a2.η_tgt
  have e5 := a2.ε_src; have e6 := a2.ε_tgt; have e7 := a3.ε_src; have e8 := a3.ε_tgt
  unfold mate
  symm
  rw [VV_assoc _ _ _ (by simp (maxDischargeDepth := 6) [*, K.comp1_assoc, K.id1_comp1, K.comp1_id1])
      (by simp (maxDischargeDepth := 6) [*, K.comp1_assoc, K.id1_comp1, K.comp1_id1]),
    VV_assoc _ _ _ (by simp (maxDischargeDepth := 6) [*, K.comp1_assoc, K.id1_comp1, K.comp1_id1])
      (by simp (maxDischargeDepth := 6) [*, K.comp1_assoc, K.id1_comp1, K.comp1_id1])]
  -- step 1
  rw [← xchW (K.id1 A) a1.η a2.R a3.ε (K.id1 B) _
    (X1 := K.comp1 a1.R (K.comp1 a1.L a2.R)) (X2 := K.comp1 a2.R (K.comp1 a3.L a3.R))
    (by simp (maxDischargeDepth := 6) [*, K.comp1_assoc, K.id1_comp1, K.comp1_id1]) (by simp (maxDischargeDepth := 6) [*, K.comp1_assoc, K.id1_comp1, K.comp1_id1]) (by simp (maxDischargeDepth := 6) [*, K.comp1_assoc, K.id1_comp1, K.comp1_id1]) (by simp (maxDischargeDepth := 6) [*, K.comp1_assoc, K.id1_comp1, K.comp1_id1]) (by simp (maxDischargeDepth := 6) [*, K.comp1_assoc, K.id1_comp1, K.comp1_id1])]
  -- step 2
  rw [← xchW (K.id1 A) a1.η a2.R τ a3.R _
    (X1 := K.comp1 a1.R (K.comp1 a1.L a2.R)) (X2 := K.comp1 a2.R (K.comp1 a2.L a3.R))
    (by simp (maxDischargeDepth := 6) [*, K.comp1_assoc, K.id1_comp1, K.comp1_id1]) (by simp (maxDischargeDepth := 6) [*, K.comp1_assoc, K.id1_comp1, K.comp1_id1]) (by simp (maxDischargeDepth := 6) [*, K.comp1_assoc, K.id1_comp1, K.comp1_id1]) (by simp (maxDischargeDepth := 6) [*, K.comp1_assoc, K.id1_comp1, K.comp1_id1]) (by simp (maxDischargeDepth := 6) [*, K.comp1_assoc, K.id1_comp1, K.comp1_id1])]
  -- step 3
  rw [← xchW0 (K.id1 A) a1.η (K.id1 A) a2.η a3.R
    (X1 := K.comp1 a1.R a1.L) (X2 := a3.R)
    (by simp (maxDischargeDepth := 6) [*, K.comp1_assoc, K.id1_comp1, K.comp1_id1]) (by simp (maxDischargeDepth := 6) [*, K.comp1_assoc, K.id1_comp1, K.comp1_id1]) (by simp (maxDischargeDepth := 6) [*, K.comp1_assoc, K.id1_comp1, K.comp1_id1]) (by simp (maxDischargeDepth := 6) [*, K.comp1_assoc, K.id1_comp1, K.comp1_id1])]
  -- step 4
  rw [← xchW a1.R σ a2.R a3.ε (K.id1 B) _
    (X1 := K.comp1 a1.R (K.comp1 a2.L a2.R)) (X2 := K.comp1 a2.R (K.comp1 a3.L a3.R))
    (by simp (maxDischargeDepth := 6) [*, K.comp1_assoc, K.id1_comp1, K.comp1_id1]) (by simp (maxDischargeDepth := 6) [*, K.comp1_assoc, K.id1_comp1, K.comp1_id1]) (by simp (maxDischargeDepth := 6) [*, K.comp1_assoc, K.id1_comp1, K.comp1_id1]) (by simp (maxDischargeDepth := 6) [*, K.comp1_assoc, K.id1_comp1, K.comp1_id1]) (by simp (maxDischargeDepth := 6) [*, K.comp1_assoc, K.id1_comp1, K.comp1_id1])]
  -- step 5
  rw [← xchW a1.R σ a2.R τ a3.R _
    (X1 := K.comp1 a1.R (K.comp1 a2.L a2.R)) (X2 := K.comp1 a2.R (K.comp1 a2.L a3.R))
    (by simp (maxDischargeDepth := 6) [*, K.comp1_assoc, K.id1_comp1, K.comp1_id1]) (by simp (maxDischargeDepth := 6) [*, K.comp1_assoc, K.id1_comp1, K.comp1_id1]) (by simp (maxDischargeDepth := 6) [*, K.comp1_assoc, K.id1_comp1, K.comp1_id1]) (by simp (maxDischargeDepth := 6) [*, K.comp1_assoc, K.id1_comp1, K.comp1_id1]) (by simp (maxDischargeDepth := 6) [*, K.comp1_assoc, K.id1_comp1, K.comp1_id1])]
  -- step 6
  rw [← xchW a1.R σ (K.id1 A) a2.η a3.R _
    (X1 := K.comp1 a1.R a2.L) (X2 := a3.R)
    (by simp (maxDischargeDepth := 6) [*, K.comp1_assoc, K.id1_comp1, K.comp1_id1]) (by simp (maxDischargeDepth := 6) [*, K.comp1_assoc, K.id1_comp1, K.comp1_id1]) (by simp (maxDischargeDepth := 6) [*, K.comp1_assoc, K.id1_comp1, K.comp1_id1]) (by simp (maxDischargeDepth := 6) [*, K.comp1_assoc, K.id1_comp1, K.comp1_id1]) (by simp (maxDischargeDepth := 6) [*, K.comp1_assoc, K.id1_comp1, K.comp1_id1])]
  -- step 7
  rw [← xchW a1.R a2.ε (K.id1 B) a3.ε (K.id1 B) _
    (X1 := a1.R) (X2 := K.comp1 a3.L a3.R)
    (by simp (maxDischargeDepth := 6) [*, K.comp1_assoc, K.id1_comp1, K.comp1_id1]) (by simp (maxDischargeDepth := 6) [*, K.comp1_assoc, K.id1_comp1, K.comp1_id1]) (by simp (maxDischargeDepth := 6) [*, K.comp1_assoc, K.id1_comp1, K.comp1_id1]) (by simp (maxDischargeDepth := 6) [*, K.comp1_assoc, K.id1_comp1, K.comp1_id1]) (by simp (maxDischargeDepth := 6) [*, K.comp1_assoc, K.id1_comp1, K.comp1_id1])]
  -- step 8
  rw [← xchW a1.R a2.ε (K.id1 B) τ a3.R _
    (X1 := a1.R) (X2 := K.comp1 a2.L a3.R)
    (by simp (maxDischargeDepth := 6) [*, K.comp1_assoc, K.id1_comp1, K.comp1_id1]) (by simp (maxDischargeDepth := 6) [*, K.comp1_assoc, K.id1_comp1, K.comp1_id1]) (by simp (maxDischargeDepth := 6) [*, K.comp1_assoc, K.id1_comp1, K.comp1_id1]) (by simp (maxDischargeDepth := 6) [*, K.comp1_assoc, K.id1_comp1, K.comp1_id1]) (by simp (maxDischargeDepth := 6) [*, K.comp1_assoc, K.id1_comp1, K.comp1_id1])]
  -- step 9
  rw [← W_RW a1.R a2.ε a2.L a3.R, ← W_LW a1.R a2.L a2.η a3.R,
    VV_W' a1.R (RW a2.ε a2.L) (LW a2.L a2.η) a3.R _ (by simp (maxDischargeDepth := 6) [*, K.comp1_assoc, K.id1_comp1, K.comp1_id1]) (by simp (maxDischargeDepth := 6) [*, K.comp1_assoc, K.id1_comp1, K.comp1_id1]), a2.tri1, W_ID, VV_ID_left _ _ (by simp (maxDischargeDepth := 6) [*, K.comp1_assoc, K.id1_comp1, K.comp1_id1]),
    ← VV_W a1.R τ σ a3.R (by simp (maxDischargeDepth := 6) [*, K.comp1_assoc, K.id1_comp1, K.comp1_id1]), VV_assoc _ _ _ (by simp (maxDischargeDepth := 6) [*, K.comp1_assoc, K.id1_comp1, K.comp1_id1]) (by simp (maxDischargeDepth := 6) [*, K.comp1_assoc, K.id1_comp1, K.comp1_id1])]

end adj

section adj2

variable {K : MonoidalTwoCat}

theorem VV_IDl {A B : K.Obj} {a : Cell K A B} {f : K.Hom A B} (h : f = a.tgt) :
    VV (ID f) a = a := VV_ID_left a f h.symm

theorem VV_IDr {A B : K.Obj} {b : Cell K A B} {f : K.Hom A B} (h : f = b.src) :
    VV b (ID f) = b := VV_ID_right b f h

theorem VV_IDID {A B : K.Obj} (f g : K.Hom A B) (h : f = g) : VV (ID g) (ID f) = ID f :=
  VV_ID_left (ID f) g h

theorem CA.ext' {A B : K.Obj} {a b : CA K A B} (hL : a.L = b.L) (hR : a.R = b.R)
    (hη : a.η = b.η) (hε : a.ε = b.ε) : a = b := by
  cases a; cases b; simp only at hL hR hη hε; subst hL hR hη hε; rfl

def CA.ofAdj {A B : K.Obj} {L : K.Hom A B} {R : K.Hom B A} (adj : Adjunction K L R) :
    CA K A B where
  L := L
  R := R
  η := Cell.mk' adj.unit
  ε := Cell.mk' adj.counit
  η_src := rfl
  η_tgt := rfl
  ε_src := rfl
  ε_tgt := rfl
  tri1 := by
    have h := congrArg Cell.mk' adj.left_triangle
    simp only [mk_vcomp, mk_eqToTwo, mk_lwhisker, mk_rwhisker, mk_id2] at h
    simp (disch := simp [K.comp1_assoc, K.comp1_id1, K.id1_comp1]) only
      [VV_IDr, VV_IDl] at h
    exact h
  tri2 := by
    have h := congrArg Cell.mk' adj.right_triangle
    simp only [mk_vcomp, mk_eqToTwo, mk_lwhisker, mk_rwhisker, mk_id2] at h
    simp (disch := simp [K.comp1_assoc, K.comp1_id1, K.id1_comp1]) only
      [VV_IDr, VV_IDl] at h
    exact h

def CA.iso {A B : K.Obj} (f : K.Hom A B) (g : K.Hom B A) (h1 : K.comp1 g f = K.id1 A)
    (h2 : K.comp1 f g = K.id1 B) : CA K A B where
  L := f
  R := g
  η := ID (K.id1 A)
  ε := ID (K.id1 B)
  η_src := rfl
  η_tgt := h1.symm
  ε_src := h2.symm
  ε_tgt := rfl
  tri1 := by
    rw [RW_ID, LW_ID, VV_IDID _ _ (by rw [K.id1_comp1, K.comp1_id1]), ID_congr (K.comp1_id1 f)]
  tri2 := by
    rw [RW_ID, LW_ID, VV_IDID _ _ (by rw [K.id1_comp1, K.comp1_id1]), ID_congr (K.id1_comp1 g)]

def CA.idA (A : K.Obj) : CA K A A :=
  CA.iso (K.id1 A) (K.id1 A) (K.id1_comp1 _) (K.id1_comp1 _)

theorem VV_cancel {A B : K.Obj} {x y z r : Cell K A B} (h : VV x y = z) (h1 : r.tgt = y.src)
    (h2 : y.tgt = x.src) : VV x (VV y r) = VV z r := by
  rw [← VV_assoc _ _ _ h1 h2, h]

noncomputable def CA.comp {A B C : K.Obj} (a : CA K A B) (b : CA K B C) : CA K A C where
  L := K.comp1 b.L a.L
  R := K.comp1 a.R b.R
  η := VV (W a.R b.η a.L) a.η
  ε := VV b.ε (W b.L a.ε b.R)
  η_src := by simp
  η_tgt := by
    rw [tgt_VV] <;> simp [K.comp1_assoc, K.id1_comp1, K.comp1_id1]
  ε_src := by simp [K.comp1_assoc]
  ε_tgt := by
    rw [tgt_VV] <;> simp [K.comp1_assoc, K.id1_comp1, K.comp1_id1]
  tri1 := by
    simp (disch := simp [K.comp1_assoc, K.comp1_id1, K.id1_comp1]) only
      [RW_VV, LW_VV, RW_RW, LW_LW, RW_LW, VV_assoc]
    have t1 := congrArg (fun c => RW c a.L) b.tri1
    have t2 := congrArg (LW b.L) a.tri1
    simp (disch := simp [K.comp1_assoc, K.comp1_id1, K.id1_comp1]) only
      [RW_VV, LW_VV, RW_RW, LW_LW, RW_LW, VV_assoc, RW_ID, LW_ID] at t1 t2
    rw [← xchW b.L a.ε (K.id1 _) b.η a.L _ (X1 := b.L) (X2 := a.L), VV_cancel t1, VV_IDl, t2]
    all_goals simp [K.comp1_assoc, K.comp1_id1, K.id1_comp1]
  tri2 := by
    simp (disch := simp [K.comp1_assoc, K.comp1_id1, K.id1_comp1]) only
      [RW_VV, LW_VV, RW_RW, LW_LW, RW_LW, VV_assoc]
    have t1 := congrArg (LW a.R) b.tri2
    have t2 := congrArg (fun c => RW c b.R) a.tri2
    simp (disch := simp [K.comp1_assoc, K.comp1_id1, K.id1_comp1]) only
      [RW_VV, LW_VV, RW_RW, LW_LW, RW_LW, VV_assoc, RW_ID, LW_ID] at t1 t2
    rw [xchW a.R b.η (K.id1 _) a.ε b.R _ (X3 := b.R) (X4 := a.R), VV_cancel t1, VV_IDl, t2]
    all_goals simp [K.comp1_assoc, K.comp1_id1, K.id1_comp1]

theorem mate_ID {A B : K.Obj} (a : CA K A B) : mate a a (ID a.L) = ID a.R := by
  unfold mate
  simp (disch := simp [K.comp1_assoc, K.comp1_id1, K.id1_comp1]) only
    [W_ID, W, RW_id1, LW_id1, VV_IDl, a.tri2]

def CA.tens {A₁ A₂ B₁ B₂ : K.Obj} (a : CA K A₁ B₁) (b : CA K A₂ B₂) :
    CA K (K.tensObj A₁ A₂) (K.tensObj B₁ B₂) where
  L := K.tensHom a.L b.L
  R := K.tensHom a.R b.R
  η := TT a.η b.η
  ε := TT a.ε b.ε
  η_src := by simp [K.tensHom_id1]
  η_tgt := by simp [K.tensHom_comp1]
  ε_src := by simp [K.tensHom_comp1]
  ε_tgt := by simp [K.tensHom_id1]
  tri1 := by
    rw [RW_TT, LW_TT, ← TT_VV, a.tri1, b.tri1, TT_ID]
    all_goals simp [K.comp1_assoc]
  tri2 := by
    rw [LW_TT, RW_TT, ← TT_VV, a.tri2, b.tri2, TT_ID]
    all_goals simp [K.comp1_assoc]

theorem mate_TT {A₁ A₂ B₁ B₂ : K.Obj} (a1 a2 : CA K A₁ B₁) (b1 b2 : CA K A₂ B₂)
    (σ : Cell K A₁ B₁) (τ : Cell K A₂ B₂)
    (hσs : σ.src = a1.L) (hσt : σ.tgt = a2.L) (hτs : τ.src = b1.L) (hτt : τ.tgt = b2.L) :
    mate (CA.tens a1 b1) (CA.tens a2 b2) (TT σ τ) = TT (mate a1 a2 σ) (mate b1 b2 τ) := by
  unfold mate
  simp only [CA.tens]
  simp only [W, LW_id1, RW_id1, RW_TT, LW_TT]
  rw [← TT_VV, ← TT_VV]
  all_goals simp [*, K.comp1_assoc, K.id1_comp1, K.comp1_id1]

theorem mate_RW {A B C : K.Obj} (a : CA K A B) (b1 b2 : CA K B C) (σ : Cell K B C)
    (hσs : σ.src = b1.L) (hσt : σ.tgt = b2.L) :
    mate (CA.comp a b1) (CA.comp a b2) (RW σ a.L) = LW a.R (mate b1 b2 σ) := by
  unfold mate
  simp only [CA.comp]
  simp (disch := simp [*, K.comp1_assoc, K.comp1_id1, K.id1_comp1]) only
    [W, RW_VV, LW_VV, RW_RW, LW_LW, RW_LW, VV_assoc, RW_id1, LW_id1, K.id1_comp1, K.comp1_id1]
  have t := congrArg (fun c => RW c b2.R) a.tri2
  simp (disch := simp [*, K.comp1_assoc, K.comp1_id1, K.id1_comp1]) only
    [W, RW_VV, LW_VV, RW_RW, LW_LW, RW_LW, VV_assoc, RW_ID, LW_ID, K.id1_comp1, K.comp1_id1] at t
  rw [xchW _ σ (K.id1 _) a.ε b2.R _ (X3 := b2.R) (X4 := K.comp1 (K.comp1 a.R b1.R) b1.L)]
  rw [xchW _ b1.η (K.id1 _) a.ε b2.R _ (X3 := b2.R) (X4 := a.R)]
  rw [t, VV_IDr]
  all_goals simp [*, K.comp1_assoc, K.comp1_id1, K.id1_comp1]

theorem mate_LW {A B C : K.Obj} (a1 a2 : CA K A B) (b : CA K B C) (σ : Cell K A B)
    (hσs : σ.src = a1.L) (hσt : σ.tgt = a2.L) :
    mate (CA.comp a1 b) (CA.comp a2 b) (LW b.L σ) = RW (mate a1 a2 σ) b.R := by
  unfold mate
  simp only [CA.comp]
  simp (disch := simp [*, K.comp1_assoc, K.comp1_id1, K.id1_comp1]) only
    [W, RW_VV, LW_VV, RW_RW, LW_LW, RW_LW, VV_assoc, RW_id1, LW_id1, K.id1_comp1, K.comp1_id1]
  have t := congrArg (LW a1.R) b.tri2
  simp (disch := simp [*, K.comp1_assoc, K.comp1_id1, K.id1_comp1]) only
    [W, RW_VV, LW_VV, RW_RW, LW_LW, RW_LW, VV_assoc, RW_ID, LW_ID, K.id1_comp1, K.comp1_id1] at t
  rw [xchW a1.R b.η (K.id1 _) σ _ _ (X3 := K.comp1 a2.L (K.comp1 a2.R b.R)) (X4 := a1.R)]
  rw [xchW a1.R b.η (K.id1 _) a2.ε b.R _ (X3 := b.R) (X4 := a1.R)]
  rw [VV_cancel t, VV_IDl]
  all_goals simp [*, K.comp1_assoc, K.comp1_id1, K.id1_comp1]

theorem mate_src {A B : K.Obj} (a1 a2 : CA K A B) (σ : Cell K A B) :
    (mate a1 a2 σ).src = a2.R := by
  unfold mate; simp [K.id1_comp1]

theorem mate_tgt {A B : K.Obj} (a1 a2 : CA K A B) (σ : Cell K A B)
    (hσs : σ.src = a1.L) (hσt : σ.tgt = a2.L) : (mate a1 a2 σ).tgt = a1.R := by
  unfold mate
  rw [tgt_VV] <;> simp [*, K.comp1_assoc, K.id1_comp1, K.comp1_id1]

def Cell.toHom {A B : K.Obj} (c : Cell K A B) {f g : K.Hom A B} (h1 : c.src = f)
    (h2 : c.tgt = g) : K.TwoHom f g := h1 ▸ h2 ▸ c.2

theorem mk_toHom {A B : K.Obj} (c : Cell K A B) {f g : K.Hom A B} (h1 : c.src = f)
    (h2 : c.tgt = g) : Cell.mk' (c.toHom h1 h2) = c := by
  subst h1 h2; rfl

theorem VV_ID_mid {A B : K.Obj} {x y : Cell K A B} {f : K.Hom A B} (h1 : f = y.tgt) :
    VV x (VV (ID f) y) = VV x y := by rw [VV_IDl h1]

theorem CA.comp_assoc {A B C D : K.Obj} (a : CA K A B) (b : CA K B C) (c : CA K C D) :
    CA.comp (CA.comp a b) c = CA.comp a (CA.comp b c) := by
  apply CA.ext'
  · simp [CA.comp, K.comp1_assoc]
  · simp [CA.comp, K.comp1_assoc]
  · simp only [CA.comp]
    simp (disch := simp [K.comp1_assoc, K.comp1_id1, K.id1_comp1]) only
      [W, RW_VV, LW_VV, RW_RW, LW_LW, RW_LW, VV_assoc, RW_id1, LW_id1, K.id1_comp1, K.comp1_id1,
        K.comp1_assoc]
  · simp only [CA.comp]
    simp (disch := simp [K.comp1_assoc, K.comp1_id1, K.id1_comp1]) only
      [W, RW_VV, LW_VV, RW_RW, LW_LW, RW_LW, VV_assoc, RW_id1, LW_id1, K.id1_comp1, K.comp1_id1,
        K.comp1_assoc]

theorem CA.comp_idA {A B : K.Obj} (a : CA K A B) : CA.comp a (CA.idA B) = a := by
  apply CA.ext'
  · exact K.id1_comp1 _
  · exact K.comp1_id1 _
  · simp only [CA.comp, CA.idA, CA.iso]
    simp (disch := simp [K.comp1_assoc, K.comp1_id1, K.id1_comp1]) only
      [W, RW_ID, LW_ID, VV_IDl, VV_IDr]
  · simp only [CA.comp, CA.idA, CA.iso]
    simp (disch := simp [K.comp1_assoc, K.comp1_id1, K.id1_comp1]) only
      [W, RW_id1, LW_id1, VV_IDl, VV_IDr]

theorem CA.idA_comp {A B : K.Obj} (a : CA K A B) : CA.comp (CA.idA A) a = a := by
  apply CA.ext'
  · exact K.comp1_id1 _
  · exact K.id1_comp1 _
  · simp only [CA.comp, CA.idA, CA.iso]
    simp (disch := simp [K.comp1_assoc, K.comp1_id1, K.id1_comp1]) only
      [W, RW_id1, LW_id1, VV_IDl, VV_IDr]
  · simp only [CA.comp, CA.idA, CA.iso]
    simp (disch := simp [K.comp1_assoc, K.comp1_id1, K.id1_comp1]) only
      [W, RW_ID, LW_ID, VV_IDl, VV_IDr]

theorem CA.tens_comp {A₁ B₁ C₁ A₂ B₂ C₂ : K.Obj} (a : CA K A₁ B₁) (b : CA K B₁ C₁)
    (c : CA K A₂ B₂) (d : CA K B₂ C₂) :
    CA.tens (CA.comp a b) (CA.comp c d) = CA.comp (CA.tens a c) (CA.tens b d) := by
  apply CA.ext'
  · exact (K.tensHom_comp1 _ _ _ _).symm
  · exact (K.tensHom_comp1 _ _ _ _).symm
  · simp only [CA.comp, CA.tens]
    rw [TT_VV]
    · simp only [W, RW_TT, LW_TT]
    all_goals simp [K.comp1_assoc, K.comp1_id1, K.id1_comp1]
  · simp only [CA.comp, CA.tens]
    rw [TT_VV]
    · simp only [W, RW_TT, LW_TT]
    all_goals simp [K.comp1_assoc, K.comp1_id1, K.id1_comp1]

theorem CA.iso_ext {A B : K.Obj} {f f' : K.Hom A B} {g g' : K.Hom B A} (h1 h2 h1' h2')
    (hf : f = f') (hg : g = g') : CA.iso f g h1 h2 = CA.iso f' g' h1' h2' := by
  subst hf hg; rfl

theorem CA.comp_iso {A B C : K.Obj} (f : K.Hom A B) (g : K.Hom B A) (h1 h2)
    (f' : K.Hom B C) (g' : K.Hom C B) (h1' h2') :
    CA.comp (CA.iso f g h1 h2) (CA.iso f' g' h1' h2') =
      CA.iso (K.comp1 f' f) (K.comp1 g g')
        (by rw [K.comp1_assoc, ← K.comp1_assoc g', h1', K.id1_comp1, h1])
        (by rw [K.comp1_assoc, ← K.comp1_assoc f, h2, K.id1_comp1, h2']) := by
  apply CA.ext'
  · rfl
  · rfl
  · simp only [CA.comp, CA.iso]
    simp (disch := simp [K.comp1_assoc, K.comp1_id1, K.id1_comp1, h1, h2, h1', h2']) only
      [W, RW_ID, LW_ID, VV_IDl, VV_IDr]
    try exact ID_congr (by simp [K.comp1_assoc, K.comp1_id1, K.id1_comp1, h1, h2, h1', h2'])
  · simp only [CA.comp, CA.iso]
    simp (disch := simp [K.comp1_assoc, K.comp1_id1, K.id1_comp1, h1, h2, h1', h2']) only
      [W, RW_ID, LW_ID, VV_IDl, VV_IDr]
    try exact ID_congr (by simp [K.comp1_assoc, K.comp1_id1, K.id1_comp1, h1, h2, h1', h2'])

theorem CA.tens_iso {A₁ B₁ A₂ B₂ : K.Obj} (f : K.Hom A₁ B₁) (g : K.Hom B₁ A₁) (h1 h2)
    (f' : K.Hom A₂ B₂) (g' : K.Hom B₂ A₂) (h1' h2') :
    CA.tens (CA.iso f g h1 h2) (CA.iso f' g' h1' h2') =
      CA.iso (K.tensHom f f') (K.tensHom g g')
        (by rw [K.tensHom_comp1, h1, h1', K.tensHom_id1])
        (by rw [K.tensHom_comp1, h2, h2', K.tensHom_id1]) := by
  apply CA.ext'
  · rfl
  · rfl
  · simp only [CA.tens, CA.iso, TT_ID, K.tensHom_id1]
  · simp only [CA.tens, CA.iso, TT_ID, K.tensHom_id1]

theorem CA.tens_comp_id {A₁ B₁ C₁ A₂ : K.Obj} (a : CA K A₁ B₁) (b : CA K B₁ C₁) :
    CA.tens (CA.comp a b) (CA.idA A₂) = CA.comp (CA.tens a (CA.idA A₂)) (CA.tens b (CA.idA A₂)) := by
  rw [← CA.tens_comp, CA.comp_idA]

theorem CA.tens_id_comp {A₁ B₁ C₁ A₂ : K.Obj} (a : CA K A₁ B₁) (b : CA K B₁ C₁) :
    CA.tens (CA.idA A₂) (CA.comp a b) = CA.comp (CA.tens (CA.idA A₂) a) (CA.tens (CA.idA A₂) b) := by
  rw [← CA.tens_comp, CA.comp_idA]

theorem CA.tens_idA (A B : K.Obj) : CA.tens (CA.idA A) (CA.idA B) = CA.idA (K.tensObj A B) := by
  unfold CA.idA
  rw [CA.tens_iso]
  exact CA.iso_ext _ _ _ _ (K.tensHom_id1 _ _) (K.tensHom_id1 _ _)

def αi (A B C : K.Obj) : CA K (K.tensObj A (K.tensObj B C)) (K.tensObj (K.tensObj A B) C) :=
  CA.iso (K.αInv A B C) (K.α A B C) (K.α_αInv A B C) (K.αInv_α A B C)

def lui (A : K.Obj) : CA K A (K.tensObj K.tensUnit A) :=
  CA.iso (K.luInv A) (K.lu A) (K.lu_luInv A) (K.luInv_lu A)

def ρi (A : K.Obj) : CA K A (K.tensObj A K.tensUnit) :=
  CA.iso (K.ρInv A) (K.ρ A) (K.ρ_ρInv A) (K.ρInv_ρ A)

theorem comp1_cancel {A B : K.Obj} {f : K.Hom B A} {g : K.Hom A B} (h : K.comp1 f g = K.id1 A)
    {Z : K.Obj} {X : K.Hom Z A} : K.comp1 f (K.comp1 g X) = X := by
  rw [← K.comp1_assoc, h, K.id1_comp1]

theorem tensHom_comp1_assoc {A₁ B₁ C₁ A₂ B₂ C₂ Z : K.Obj}
    (g₁ : K.Hom B₁ C₁) (f₁ : K.Hom A₁ B₁) (g₂ : K.Hom B₂ C₂) (f₂ : K.Hom A₂ B₂)
    (X : K.Hom Z (K.tensObj A₁ A₂)) :
    K.comp1 (K.tensHom g₁ g₂) (K.comp1 (K.tensHom f₁ f₂) X) =
      K.comp1 (K.tensHom (K.comp1 g₁ f₁) (K.comp1 g₂ f₂)) X := by
  rw [← K.comp1_assoc, K.tensHom_comp1]

theorem inv_unique {A B : K.Obj} {f f' : K.Hom A B} {g g' : K.Hom B A} (hf : f = f')
    (h1 : K.comp1 f g = K.id1 B) (h2 : K.comp1 g' f' = K.id1 A) : g = g' := by
  subst hf
  calc g = K.comp1 (K.comp1 g' f) g := by rw [h2, K.id1_comp1]
    _ = g' := by rw [K.comp1_assoc, h1, K.comp1_id1]

theorem αInv_pentagon (C : K.Obj) :
    K.comp1 (K.comp1 (K.tensHom (K.αInv C C C) (K.id1 C)) (K.αInv C (K.tensObj C C) C))
      (K.tensHom (K.id1 C) (K.αInv C C C)) =
    K.comp1 (K.αInv (K.tensObj C C) C C) (K.αInv C C (K.tensObj C C)) := by
  have hp : K.comp1 (K.tensHom (K.id1 C) (K.α C C C))
      (K.comp1 (K.α C (K.tensObj C C) C) (K.tensHom (K.α C C C) (K.id1 C))) =
      K.comp1 (K.α C C (K.tensObj C C)) (K.α (K.tensObj C C) C C) := by
    rw [← K.pentagon1]
  refine inv_unique hp ?_ ?_
  · simp only [K.comp1_assoc, tensHom_comp1_assoc, K.tensHom_comp1, K.α_αInv, K.id1_comp1,
      K.tensHom_id1, comp1_cancel (K.α_αInv _ _ _)]
  · simp only [K.comp1_assoc]
    rw [comp1_cancel (K.αInv_α _ _ _)]
    exact K.αInv_α _ _ _

theorem αInv_nat1 {A B C A' B' C' : K.Obj} (f : K.Hom A A') (g : K.Hom B B') (h : K.Hom C C') :
    K.comp1 (K.tensHom (K.tensHom f g) h) (K.αInv A B C) =
    K.comp1 (K.αInv A' B' C') (K.tensHom f (K.tensHom g h)) := by
  have e := congrArg (fun x => K.comp1 (K.αInv A' B' C') (K.comp1 x (K.αInv A B C))) (K.α_nat1 f g h)
  simp only [← K.comp1_assoc, K.αInv_α, K.id1_comp1] at e
  simp only [K.comp1_assoc, K.α_αInv, K.comp1_id1] at e
  exact e

theorem αInv_nat1_assoc {A B C A' B' C' Z : K.Obj} (f : K.Hom A A') (g : K.Hom B B') (h : K.Hom C C')
    (X : K.Hom Z (K.tensObj A (K.tensObj B C))) :
    K.comp1 (K.tensHom (K.tensHom f g) h) (K.comp1 (K.αInv A B C) X) =
    K.comp1 (K.αInv A' B' C') (K.comp1 (K.tensHom f (K.tensHom g h)) X) := by
  rw [← K.comp1_assoc, αInv_nat1, K.comp1_assoc]

theorem α_push {A B C A' B' C' Z : K.Obj} (f : K.Hom A A') (g : K.Hom B B') (h : K.Hom C C')
    (X : K.Hom Z (K.tensObj (K.tensObj A B) C)) :
    K.comp1 (K.tensHom f (K.tensHom g h)) (K.comp1 (K.α A B C) X) =
    K.comp1 (K.α A' B' C') (K.comp1 (K.tensHom (K.tensHom f g) h) X) := by
  rw [← K.comp1_assoc, ← K.α_nat1, K.comp1_assoc]

theorem α_push0 {A B C A' B' C' : K.Obj} (f : K.Hom A A') (g : K.Hom B B') (h : K.Hom C C') :
    K.comp1 (K.tensHom f (K.tensHom g h)) (K.α A B C) =
    K.comp1 (K.α A' B' C') (K.tensHom (K.tensHom f g) h) := (K.α_nat1 f g h).symm

theorem αInv_push {A B C A' B' C' Z : K.Obj} (f : K.Hom A A') (g : K.Hom B B') (h : K.Hom C C')
    (X : K.Hom Z (K.tensObj A (K.tensObj B C))) :
    K.comp1 (K.αInv A' B' C') (K.comp1 (K.tensHom f (K.tensHom g h)) X) =
    K.comp1 (K.tensHom (K.tensHom f g) h) (K.comp1 (K.αInv A B C) X) := by
  rw [← K.comp1_assoc, ← αInv_nat1, K.comp1_assoc]

theorem αInv_push0 {A B C A' B' C' : K.Obj} (f : K.Hom A A') (g : K.Hom B B') (h : K.Hom C C') :
    K.comp1 (K.αInv A' B' C') (K.tensHom f (K.tensHom g h)) =
    K.comp1 (K.tensHom (K.tensHom f g) h) (K.αInv A B C) := (αInv_nat1 f g h).symm

theorem tensHom_idid_comp {A B Z : K.Obj} (X : K.Hom Z (K.tensObj A B)) :
    K.comp1 (K.tensHom (K.id1 A) (K.id1 B)) X = X := by rw [K.tensHom_id1, K.id1_comp1]

theorem comp_tensHom_idid {A B Z : K.Obj} (X : K.Hom (K.tensObj A B) Z) :
    K.comp1 X (K.tensHom (K.id1 A) (K.id1 B)) = X := by rw [K.tensHom_id1, K.comp1_id1]

theorem αInv_pent_assoc (C : K.Obj) {Z : K.Obj} (X : K.Hom Z (K.tensObj C (K.tensObj C (K.tensObj C C)))) :
    K.comp1 (K.tensHom (K.αInv C C C) (K.id1 C)) (K.comp1 (K.αInv C (K.tensObj C C) C)
      (K.comp1 (K.tensHom (K.id1 C) (K.αInv C C C)) X)) =
    K.comp1 (K.αInv (K.tensObj C C) C C) (K.comp1 (K.αInv C C (K.tensObj C C)) X) := by
  have h := congrArg (fun y => K.comp1 y X) (αInv_pentagon C)
  simp only [K.comp1_assoc] at h
  exact h

theorem α_nat1_assoc {A B C A' B' C' Z : K.Obj} (f : K.Hom A A') (g : K.Hom B B') (h : K.Hom C C')
    (X : K.Hom Z (K.tensObj (K.tensObj A B) C)) :
    K.comp1 (K.α A' B' C') (K.comp1 (K.tensHom (K.tensHom f g) h) X) =
    K.comp1 (K.tensHom f (K.tensHom g h)) (K.comp1 (K.α A B C) X) := by
  rw [← K.comp1_assoc, K.α_nat1, K.comp1_assoc]

theorem split_l {A B C' X : K.Obj} (f : K.Hom B C') (g : K.Hom A B) :
    K.tensHom (K.comp1 f g) (K.id1 X) = K.comp1 (K.tensHom f (K.id1 X)) (K.tensHom g (K.id1 X)) := by
  rw [K.tensHom_comp1, K.id1_comp1]

theorem split_r {A B C' X : K.Obj} (f : K.Hom B C') (g : K.Hom A B) :
    K.tensHom (K.id1 X) (K.comp1 f g) = K.comp1 (K.tensHom (K.id1 X) f) (K.tensHom (K.id1 X) g) := by
  rw [K.tensHom_comp1, K.id1_comp1]

theorem CA.nat_α {A B C A' B' C' : K.Obj} (a : CA K A A') (b : CA K B B') (c : CA K C C') :
    CA.comp (CA.tens a (CA.tens b c)) (αi A' B' C') = CA.comp (αi A B C) (CA.tens (CA.tens a b) c) := by
  apply CA.ext'
  · simp only [CA.comp, CA.tens, αi, CA.iso]
    exact (αInv_nat1 _ _ _).symm
  · simp only [CA.comp, CA.tens, αi, CA.iso]
    exact (K.α_nat1 _ _ _).symm
  · simp only [CA.comp, CA.tens, αi, CA.iso, W]
    rw [RW_ID, LW_ID, VV_IDl, VV_IDr, ← RW_LW, α_nat_cell, RW_RW, K.α_αInv, RW_id1]
    all_goals simp [K.tensHom_id1, K.tensHom_comp1, K.comp1_assoc, K.α_αInv, K.id1_comp1, K.comp1_id1]
  · simp only [CA.comp, CA.tens, αi, CA.iso, W]
    rw [RW_ID, LW_ID, VV_IDl, VV_IDr, ← α_nat_cell, LW_LW, K.αInv_α, LW_id1]
    all_goals simp [K.tensHom_id1, K.tensHom_comp1, K.comp1_assoc, K.αInv_α, K.id1_comp1, K.comp1_id1]

theorem CA.nat_α_assoc {A B C A' B' C' D : K.Obj} (a : CA K A A') (b : CA K B B') (c : CA K C C')
    (r : CA K (K.tensObj (K.tensObj A' B') C') D) :
    CA.comp (CA.tens a (CA.tens b c)) (CA.comp (αi A' B' C') r) =
      CA.comp (αi A B C) (CA.comp (CA.tens (CA.tens a b) c) r) := by
  rw [← CA.comp_assoc, CA.nat_α, CA.comp_assoc]

theorem TT_ID_LW {A₁ A₂ B₂ C₂ : K.Obj} (f : K.Hom A₁ A₁) (g : K.Hom B₂ C₂) (y : Cell K A₂ B₂) :
    TT (ID f) (LW g y) = LW (K.tensHom (K.id1 A₁) g) (TT (ID f) y) := by
  rw [LW_TT, LW_id1]

theorem TT_LW_ID {A₁ B₁ C₁ A₂ : K.Obj} (f : K.Hom A₂ A₂) (g : K.Hom B₁ C₁) (y : Cell K A₁ B₁) :
    TT (LW g y) (ID f) = LW (K.tensHom g (K.id1 A₂)) (TT y (ID f)) := by
  rw [LW_TT, LW_id1]

theorem LW_pair_cancel {A B C : K.Obj} (P : K.Hom B C) (y y' : Cell K A B)
    (h : VV y' y = ID y.src) (h1 : y.tgt = y'.src) :
    VV (LW P y') (LW P y) = ID (K.comp1 P y.src) := by
  rw [← LW_VV _ _ _ h1, h, LW_ID]

theorem LW_pair_cancel' {A B C : K.Obj} (P P' : K.Hom B C) (hP : P' = P) {f g : K.Hom A B}
    (i : TwoIso K f g) : VV (LW P' (Cell.mk' i.hom)) (LW P (Cell.mk' i.inv)) = ID (K.comp1 P g) := by
  subst hP; rw [← LW_VV _ _ _ rfl, ← mk_vcomp, i.hom_inv, mk_id2, LW_ID]

theorem left_right_inv {A B : K.Obj} {T S Z : Cell K A B} {p q : K.Hom A B}
    (h1 : VV T Z = ID q) (h2 : VV Z S = ID p) (hT : p = T.src) (hS : q = S.tgt)
    (hZ1 : S.tgt = Z.src) (hZ2 : Z.tgt = T.src) : T = S := by
  calc T = VV T (ID p) := (VV_IDr hT).symm
    _ = VV T (VV Z S) := by rw [h2]
    _ = VV (VV T Z) S := (VV_assoc _ _ _ hZ1 hZ2).symm
    _ = S := by rw [h1, VV_IDl hS]

theorem lr_from {A B : K.Obj} {T S Z1 Z2 : Cell K A B}
    (hP : Z1 = Z2)
    (h1 : VV T Z1 = ID S.tgt) (h2 : VV Z2 S = ID T.src)
    (hZ1 : S.tgt = Z1.src) (hZ2 : Z1.tgt = T.src) : T = S := by
  subst hP
  exact left_right_inv h1 h2 rfl rfl hZ1 hZ2

theorem LW_E {A B C : K.Obj} (P : K.Hom B C) {f g : K.Hom A B} (h : f = g) :
    LW P (Cell.mk' (eqToTwo h)) = Cell.mk' (eqToTwo (congrArg (K.comp1 P) h)) := by
  subst h; exact LW_ID P f

theorem VV_E_skip {A B : K.Obj} {f g : K.Hom A B} (h : f = g) (t r : Cell K A B) (ht : t.src = f)
    (hr : r.tgt = f) : VV t (VV (Cell.mk' (eqToTwo h)) r) = VV t r := by
  subst h; exact VV_ID_mid hr.symm

theorem VV_E_end {A B : K.Obj} {f g : K.Hom A B} (h : f = g) (r : Cell K A B)
    (hr : r.tgt = f) : VV (Cell.mk' (eqToTwo h)) r = r := by
  subst h; exact VV_IDl hr.symm

theorem lwhisker_eqToTwo {A B C : K.Obj} (P : K.Hom B C) {f g : K.Hom A B} (h : f = g) :
    K.lwhisker P (eqToTwo h) = eqToTwo (congrArg (K.comp1 P) h) := by
  subst h; exact K.lwhisker_id2 P f

theorem iso_cancel {A B : K.Obj} {f g : K.Hom A B} (i : TwoIso K f g) :
    VV (Cell.mk' i.inv) (Cell.mk' i.hom) = ID f := by
  rw [← mk_vcomp, i.inv_hom, mk_id2]

theorem TT_ID_cancel {A₁ A₂ B₂ : K.Obj} (h : K.Hom A₁ A₁) {f g : K.Hom A₂ B₂} (i : TwoIso K f g) :
    VV (TT (ID h) (Cell.mk' i.inv)) (TT (ID h) (Cell.mk' i.hom)) = ID (K.tensHom h f) := by
  rw [← TT_VV _ _ _ _ rfl rfl, iso_cancel, VV_IDID _ _ rfl, TT_ID]

theorem TT_cancel_ID {A₁ A₂ B₁ : K.Obj} (h : K.Hom A₂ A₂) {f g : K.Hom A₁ B₁} (i : TwoIso K f g) :
    VV (TT (Cell.mk' i.inv) (ID h)) (TT (Cell.mk' i.hom) (ID h)) = ID (K.tensHom f h) := by
  rw [← TT_VV _ _ _ _ rfl rfl, iso_cancel, VV_IDID _ _ rfl, TT_ID]

theorem W_cancel {A B C D : K.Obj} (P : K.Hom C D) (y y' : Cell K B C) (Q : K.Hom A B)
    (h : VV y' y = ID y.src) (h1 : y.tgt = y'.src) :
    VV (LW P (RW y' Q)) (LW P (RW y Q)) = ID (K.comp1 P (K.comp1 y.src Q)) := by
  rw [← LW_VV P (RW y' Q) (RW y Q) (by simp [h1]), ← RW_VV _ _ _ h1, h, RW_ID, LW_ID]

theorem RW_TT_ID_cancel {A₁ A₂ B₂ Z : K.Obj} (h : K.Hom A₁ A₁) {f g : K.Hom A₂ B₂}
    (i : TwoIso K f g) (Q : K.Hom Z (K.tensObj A₁ A₂)) :
    VV (RW (TT (ID h) (Cell.mk' i.inv)) Q) (RW (TT (ID h) (Cell.mk' i.hom)) Q) =
      ID (K.comp1 (K.tensHom h f) Q) := by
  rw [← RW_VV _ _ _ rfl, TT_ID_cancel, RW_ID]

theorem RW_TT_cancel_ID {A₁ A₂ B₁ Z : K.Obj} (h : K.Hom A₂ A₂) {f g : K.Hom A₁ B₁}
    (i : TwoIso K f g) (Q : K.Hom Z (K.tensObj A₁ A₂)) :
    VV (RW (TT (Cell.mk' i.inv) (ID h)) Q) (RW (TT (Cell.mk' i.hom) (ID h)) Q) =
      ID (K.comp1 (K.tensHom f h) Q) := by
  rw [← RW_VV _ _ _ rfl, TT_cancel_ID, RW_ID]

theorem triInv (C : K.Obj) :
    K.comp1 (K.αInv C K.tensUnit C) (K.tensHom (K.id1 C) (K.luInv C)) = K.tensHom (K.ρInv C) (K.id1 C) := by
  have hp : K.comp1 (K.tensHom (K.id1 C) (K.lu C)) (K.α C K.tensUnit C) = K.tensHom (K.ρ C) (K.id1 C) :=
    K.triangle1 C C
  refine inv_unique hp ?_ ?_
  · rw [K.comp1_assoc, comp1_cancel (K.α_αInv _ _ _), K.tensHom_comp1, K.lu_luInv, K.id1_comp1, K.tensHom_id1]
  · rw [K.tensHom_comp1, K.ρInv_ρ, K.id1_comp1, K.tensHom_id1]

def TwoIso.symm' {A B : K.Obj} {f g : K.Hom A B} (i : TwoIso K f g) : TwoIso K g f :=
  ⟨i.inv, i.hom, i.inv_hom, i.hom_inv⟩

theorem LW_pair {A B C : K.Obj} (P P' : K.Hom B C) (hP : P' = P) (y y' : Cell K A B)
    (h : VV y' y = ID y.src) (h1 : y.tgt = y'.src) :
    VV (LW P' y') (LW P y) = ID (K.comp1 P y.src) := by
  subst hP; exact LW_pair_cancel P' y y' h h1

theorem triInv_assoc (C : K.Obj) {Z : K.Obj} (X : K.Hom Z (K.tensObj C C)) :
    K.comp1 (K.αInv C K.tensUnit C) (K.comp1 (K.tensHom (K.id1 C) (K.luInv C)) X) =
      K.comp1 (K.tensHom (K.ρInv C) (K.id1 C)) X := by
  rw [← K.comp1_assoc, triInv]

theorem RW_TT_cancel_ID' {A₁ A₂ B₁ Z : K.Obj} (h : K.Hom A₂ A₂) {f g : K.Hom A₁ B₁}
    (i : TwoIso K f g) (Q : K.Hom Z (K.tensObj A₁ A₂)) :
    VV (RW (TT (Cell.mk' i.hom) (ID h)) Q) (RW (TT (Cell.mk' i.inv) (ID h)) Q) =
      ID (K.comp1 (K.tensHom g h) Q) :=
  RW_TT_cancel_ID h (TwoIso.symm' i) Q

theorem pieceRW {A B B' : K.Obj} (a1 a2 : CA K A B) (b : CA K B B') (σ : Cell K A B)
    (hs : σ.src = a1.L) (ht : σ.tgt = a2.L) (Q : K.Hom B' B) (hQ : b.R = Q) :
    RW (mate a1 a2 σ) Q = mate (CA.comp a1 b) (CA.comp a2 b) (LW b.L σ) := by
  subst hQ; rw [mate_LW a1 a2 b σ hs ht]

theorem pieceLW {A B C : K.Obj} (a : CA K A B) (b1 b2 : CA K B C) (σ : Cell K B C)
    (hs : σ.src = b1.L) (ht : σ.tgt = b2.L) (P : K.Hom B A) (hP : a.R = P) :
    LW P (mate b1 b2 σ) = mate (CA.comp a b1) (CA.comp a b2) (RW σ a.L) := by
  subst hP; rw [mate_RW a b1 b2 σ hs ht]

theorem pieceTTl {A B : K.Obj} (a1 a2 : CA K A B) (σ : Cell K A B)
    (hs : σ.src = a1.L) (ht : σ.tgt = a2.L) (X : K.Obj) :
    TT (mate a1 a2 σ) (ID (K.id1 X)) =
      mate (CA.tens a1 (CA.idA X)) (CA.tens a2 (CA.idA X)) (TT σ (ID (K.id1 X))) := by
  rw [mate_TT _ _ _ _ _ _ hs ht rfl rfl]
  exact congrArg _ (mate_ID (CA.idA X)).symm

theorem pieceTTr {A B : K.Obj} (a1 a2 : CA K A B) (σ : Cell K A B)
    (hs : σ.src = a1.L) (ht : σ.tgt = a2.L) (X : K.Obj) :
    TT (ID (K.id1 X)) (mate a1 a2 σ) =
      mate (CA.tens (CA.idA X) a1) (CA.tens (CA.idA X) a2) (TT (ID (K.id1 X)) σ) := by
  rw [mate_TT _ _ _ _ _ _ rfl rfl hs ht]
  exact congrArg (fun z => TT z _) (mate_ID (CA.idA X)).symm

theorem chain_step {A B : K.Obj} (a b c : CA K A B) (σ τ : Cell K A B) (h1 : σ.src = a.L)
    (h2 : σ.tgt = b.L) (h3 : τ.src = b.L) (h4 : τ.tgt = c.L) (e : K.Hom B A) (he : e = b.R) :
    VV (mate a b σ) (VV (ID e) (mate b c τ)) = mate a c (VV τ σ) := by
  rw [VV_IDl (by rw [he, mate_tgt b c τ h3 h4])]
  exact (mate_VV a b c σ τ h1 h2 h3 h4).symm

theorem chain_l {A B : K.Obj} (a c : CA K A B) (σ : Cell K A B) (h1 : σ.src = a.L)
    (h2 : σ.tgt = c.L) (e : K.Hom B A) (he : e = a.R) :
    VV (ID e) (mate a c σ) = mate a c σ := VV_IDl (by rw [he, mate_tgt a c σ h1 h2])

theorem chain_r {A B : K.Obj} (a c : CA K A B) (σ : Cell K A B) (e : K.Hom B A) (he : e = c.R) :
    VV (mate a c σ) (ID e) = mate a c σ := VV_IDr (by rw [he, mate_src])

end adj2

section algC

variable {K : MonoidalTwoCat}

noncomputable def isoOfMate {A B : K.Obj} (a1 a2 : CA K A B) (σ σ' : Cell K A B)
    (h1 : σ.src = a1.L) (h2 : σ.tgt = a2.L) (h3 : σ'.src = a2.L) (h4 : σ'.tgt = a1.L)
    (hi1 : VV σ' σ = ID a1.L) (hi2 : VV σ σ' = ID a2.L) : TwoIso K a2.R a1.R where
  hom := (mate a1 a2 σ).toHom (mate_src _ _ _) (mate_tgt _ _ _ h1 h2)
  inv := (mate a2 a1 σ').toHom (mate_src _ _ _) (mate_tgt _ _ _ h3 h4)
  hom_inv := by
    apply mk_inj
    rw [mk_vcomp, mk_toHom, mk_toHom, ← mate_VV a1 a2 a1 σ σ' h1 h2 h3 h4, hi1, mate_ID]
  inv_hom := by
    apply mk_inj
    rw [mk_vcomp, mk_toHom, mk_toHom, ← mate_VV a2 a1 a2 σ' σ h3 h4 h1 h2, hi2, mate_ID]

theorem mk_isoOfMate_hom {A B : K.Obj} (a1 a2 : CA K A B) (σ σ' : Cell K A B)
    (h1 : σ.src = a1.L) (h2 : σ.tgt = a2.L) (h3 : σ'.src = a2.L) (h4 : σ'.tgt = a1.L)
    (hi1 : VV σ' σ = ID a1.L) (hi2 : VV σ σ' = ID a2.L) :
    Cell.mk' (isoOfMate a1 a2 σ σ' h1 h2 h3 h4 hi1 hi2).hom = mate a1 a2 σ := mk_toHom _ _ _

theorem LW_cancel_iso {A B C : K.Obj} (g : K.Hom B C) {f₁ f₂ : K.Hom A B} (i : TwoIso K f₁ f₂) :
    VV (LW g (Cell.mk' i.hom)) (LW g (Cell.mk' i.inv)) = ID (K.comp1 g f₂) := by
  rw [← LW_VV _ _ _ rfl, ← mk_vcomp, i.hom_inv, mk_id2, LW_ID]

theorem LW_cancel_iso' {A B C : K.Obj} (g : K.Hom B C) {f₁ f₂ : K.Hom A B} (i : TwoIso K f₁ f₂) :
    VV (LW g (Cell.mk' i.inv)) (LW g (Cell.mk' i.hom)) = ID (K.comp1 g f₁) := by
  rw [← LW_VV _ _ _ rfl, ← mk_vcomp, i.inv_hom, mk_id2, LW_ID]

variable {C : K.Obj} (coalg : PseudoCoalgebra K C) {m : K.Hom (K.tensObj C C) C}
  {u : K.Hom K.tensUnit C} (adjΔ : Adjunction K coalg.Δ m) (adjε : Adjunction K coalg.ε u)

noncomputable def caL : CA K C (K.tensObj (K.tensObj C C) C) :=
  CA.comp (CA.ofAdj adjΔ) (CA.tens (CA.ofAdj adjΔ) (CA.idA C))

noncomputable def caR : CA K C (K.tensObj (K.tensObj C C) C) :=
  CA.comp (CA.ofAdj adjΔ) (CA.comp (CA.tens (CA.idA C) (CA.ofAdj adjΔ)) (αi C C C))

noncomputable def caU : CA K C (K.tensObj K.tensUnit C) :=
  CA.comp (CA.ofAdj adjΔ) (CA.tens (CA.ofAdj adjε) (CA.idA C))

noncomputable def caV : CA K C (K.tensObj C K.tensUnit) :=
  CA.comp (CA.ofAdj adjΔ) (CA.tens (CA.idA C) (CA.ofAdj adjε))

noncomputable def assocC : TwoIso K (K.comp1 m (K.tensHom m (K.id1 C)))
    (K.comp1 m (K.comp1 (K.tensHom (K.id1 C) m) (K.α C C C))) :=
  isoOfMate (caR coalg adjΔ) (caL coalg adjΔ)
    (LW (K.αInv C C C) (Cell.mk' coalg.coassoc.inv)) (LW (K.αInv C C C) (Cell.mk' coalg.coassoc.hom))
    (by simp [caR, CA.comp, CA.tens, CA.ofAdj, αi, CA.iso, CA.idA, K.comp1_assoc])
    (by simp [caL, CA.comp, CA.tens, CA.ofAdj, αi, CA.iso, CA.idA, K.comp1_assoc,
      ← K.comp1_assoc (K.αInv C C C), K.αInv_α, K.id1_comp1])
    (by simp [caL, CA.comp, CA.tens, CA.ofAdj, αi, CA.iso, CA.idA, K.comp1_assoc,
      ← K.comp1_assoc (K.αInv C C C), K.αInv_α, K.id1_comp1])
    (by simp [caR, CA.comp, CA.tens, CA.ofAdj, αi, CA.iso, CA.idA, K.comp1_assoc])
    (by rw [LW_cancel_iso]; apply ID_congr; simp [caR, CA.comp, CA.tens, CA.ofAdj, αi, CA.iso,
          CA.idA, K.comp1_assoc])
    (by rw [LW_cancel_iso']; apply ID_congr; simp [caL, CA.comp, CA.tens, CA.ofAdj, αi, CA.iso,
          CA.idA, K.comp1_assoc, ← K.comp1_assoc (K.αInv C C C), K.αInv_α, K.id1_comp1])

noncomputable def unitLC : TwoIso K (K.comp1 m (K.tensHom u (K.id1 C))) (K.lu C) :=
  isoOfMate (lui C) (caU coalg adjΔ adjε)
    (LW (K.luInv C) (Cell.mk' coalg.counitL.inv)) (LW (K.luInv C) (Cell.mk' coalg.counitL.hom))
    (by simp [lui, CA.iso, K.comp1_id1])
    (by simp [caU, CA.comp, CA.tens, CA.ofAdj, CA.iso, CA.idA, K.comp1_assoc,
      ← K.comp1_assoc (K.luInv C), K.luInv_lu, K.id1_comp1])
    (by simp [caU, CA.comp, CA.tens, CA.ofAdj, CA.iso, CA.idA, K.comp1_assoc,
      ← K.comp1_assoc (K.luInv C), K.luInv_lu, K.id1_comp1])
    (by simp [lui, CA.iso, K.comp1_id1])
    (by rw [LW_cancel_iso]; apply ID_congr; simp [lui, CA.iso, K.comp1_id1])
    (by rw [LW_cancel_iso']; apply ID_congr; simp [caU, CA.comp, CA.tens, CA.ofAdj, CA.iso,
          CA.idA, K.comp1_assoc, ← K.comp1_assoc (K.luInv C), K.luInv_lu, K.id1_comp1])

noncomputable def unitRC : TwoIso K (K.comp1 m (K.tensHom (K.id1 C) u)) (K.ρ C) :=
  isoOfMate (ρi C) (caV coalg adjΔ adjε)
    (LW (K.ρInv C) (Cell.mk' coalg.counitR.inv)) (LW (K.ρInv C) (Cell.mk' coalg.counitR.hom))
    (by simp [ρi, CA.iso, K.comp1_id1])
    (by simp [caV, CA.comp, CA.tens, CA.ofAdj, CA.iso, CA.idA, K.comp1_assoc,
      ← K.comp1_assoc (K.ρInv C), K.ρInv_ρ, K.id1_comp1])
    (by simp [caV, CA.comp, CA.tens, CA.ofAdj, CA.iso, CA.idA, K.comp1_assoc,
      ← K.comp1_assoc (K.ρInv C), K.ρInv_ρ, K.id1_comp1])
    (by simp [ρi, CA.iso, K.comp1_id1])
    (by rw [LW_cancel_iso]; apply ID_congr; simp [ρi, CA.iso, K.comp1_id1])
    (by rw [LW_cancel_iso']; apply ID_congr; simp [caV, CA.comp, CA.tens, CA.ofAdj, CA.iso,
          CA.idA, K.comp1_assoc, ← K.comp1_assoc (K.ρInv C), K.ρInv_ρ, K.id1_comp1])

theorem mk_assocC : Cell.mk' (assocC coalg adjΔ).hom =
    mate (caR coalg adjΔ) (caL coalg adjΔ) (LW (K.αInv C C C) (Cell.mk' coalg.coassoc.inv)) := by
  unfold assocC; exact mk_isoOfMate_hom _ _ _ _ _ _ _ _ _ _

theorem mk_unitLC : Cell.mk' (unitLC coalg adjΔ adjε).hom =
    mate (lui C) (caU coalg adjΔ adjε) (LW (K.luInv C) (Cell.mk' coalg.counitL.inv)) := by
  unfold unitLC; exact mk_isoOfMate_hom _ _ _ _ _ _ _ _ _ _

theorem mk_unitRC : Cell.mk' (unitRC coalg adjΔ adjε).hom =
    mate (ρi C) (caV coalg adjΔ adjε) (LW (K.ρInv C) (Cell.mk' coalg.counitR.inv)) := by
  unfold unitRC; exact mk_isoOfMate_hom _ _ _ _ _ _ _ _ _ _

theorem E1 : CA.comp (CA.ofAdj adjΔ) (CA.tens (caR coalg adjΔ) (CA.idA C)) =
    CA.comp (caL coalg adjΔ) (CA.comp (CA.tens (CA.tens (CA.idA C) (CA.ofAdj adjΔ)) (CA.idA C))
      (CA.tens (αi C C C) (CA.idA C))) := by
  simp only [caL, caR, CA.tens_comp_id, CA.comp_assoc]

theorem E4 : CA.comp (CA.ofAdj adjΔ) (CA.tens (caL coalg adjΔ) (CA.idA C)) =
    CA.comp (caL coalg adjΔ) (CA.tens (CA.tens (CA.ofAdj adjΔ) (CA.idA C)) (CA.idA C)) := by
  simp only [caL, CA.tens_comp_id, CA.comp_assoc]

theorem E2 : CA.comp (caR coalg adjΔ) (CA.comp (CA.tens (CA.tens (CA.idA C) (CA.ofAdj adjΔ)) (CA.idA C))
      (CA.tens (αi C C C) (CA.idA C))) =
    CA.comp (CA.comp (CA.ofAdj adjΔ) (CA.tens (CA.idA C) (caL coalg adjΔ)))
      (CA.comp (αi C (K.tensObj C C) C) (CA.tens (αi C C C) (CA.idA C))) := by
  simp only [caL, caR, CA.tens_id_comp, CA.comp_assoc]
  rw [CA.nat_α_assoc]

theorem E3 : CA.comp (caR coalg adjΔ) (CA.tens (CA.tens (CA.ofAdj adjΔ) (CA.idA C)) (CA.idA C)) =
    CA.comp (caL coalg adjΔ) (CA.comp (CA.tens (CA.tens (CA.idA C) (CA.idA C)) (CA.ofAdj adjΔ))
      (αi (K.tensObj C C) C C)) := by
  simp only [caL, caR, CA.comp_assoc]
  rw [← CA.nat_α, ← CA.comp_assoc (CA.tens (CA.idA C) (CA.ofAdj adjΔ)), ← CA.tens_comp,
    ← CA.comp_assoc (CA.tens (CA.ofAdj adjΔ) (CA.idA C)), ← CA.tens_comp, CA.tens_idA]
  simp only [CA.idA_comp, CA.comp_idA]

theorem E5 : CA.comp (CA.comp (CA.ofAdj adjΔ) (CA.tens (CA.idA C) (caR coalg adjΔ)))
      (CA.comp (αi C (K.tensObj C C) C) (CA.tens (αi C C C) (CA.idA C))) =
    CA.comp (caR coalg adjΔ) (CA.comp (CA.tens (CA.tens (CA.idA C) (CA.idA C)) (CA.ofAdj adjΔ))
      (αi (K.tensObj C C) C C)) := by
  simp only [caR, CA.tens_id_comp, CA.comp_assoc]
  rw [← CA.nat_α_assoc]
  congr 2
  simp only [αi, CA.idA, CA.tens_iso, CA.comp_iso]
  have hp : K.comp1 (K.tensHom (K.id1 C) (K.α C C C))
      (K.comp1 (K.α C (K.tensObj C C) C) (K.tensHom (K.α C C C) (K.id1 C))) =
      K.comp1 (K.α C C (K.tensObj C C)) (K.α (K.tensObj C C) C C) := by
    rw [← K.pentagon1]
  congr 2
  refine inv_unique hp ?_ ?_
  · simp only [K.comp1_assoc, tensHom_comp1_assoc, K.tensHom_comp1, K.α_αInv, K.id1_comp1,
      K.tensHom_id1, comp1_cancel (K.α_αInv _ _ _)]
  · simp only [K.comp1_assoc]
    rw [comp1_cancel (K.αInv_α _ _ _)]
    exact K.αInv_α _ _ _

theorem E6 : CA.comp (caR coalg adjΔ) (CA.tens (CA.tens (CA.idA C) (CA.ofAdj adjε)) (CA.idA C)) =
    CA.comp (CA.ofAdj adjΔ) (CA.comp (CA.tens (CA.idA C) (caU coalg adjΔ adjε)) (αi C K.tensUnit C)) := by
  simp only [caR, caU, CA.tens_id_comp, CA.comp_assoc]
  rw [CA.nat_α]

theorem E7 : CA.comp (CA.ofAdj adjΔ) (CA.comp (CA.tens (CA.idA C) (lui C)) (αi C K.tensUnit C)) =
    CA.comp (CA.ofAdj adjΔ) (CA.tens (ρi C) (CA.idA C)) := by
  congr 1
  simp only [lui, ρi, αi, CA.idA, CA.tens_iso, CA.comp_iso]
  have hp : K.comp1 (K.tensHom (K.id1 C) (K.lu C)) (K.α C K.tensUnit C) = K.tensHom (K.ρ C) (K.id1 C) :=
    K.triangle1 C C
  apply CA.iso_ext _ _ _ _ _ hp
  refine inv_unique hp ?_ ?_
  · rw [K.comp1_assoc, comp1_cancel (K.α_αInv _ _ _), K.tensHom_comp1, K.lu_luInv, K.id1_comp1, K.tensHom_id1]
  · rw [K.tensHom_comp1, K.ρInv_ρ, K.id1_comp1, K.tensHom_id1]

theorem E8 : CA.comp (caL coalg adjΔ) (CA.tens (CA.tens (CA.idA C) (CA.ofAdj adjε)) (CA.idA C)) =
    CA.comp (CA.ofAdj adjΔ) (CA.tens (caV coalg adjΔ adjε) (CA.idA C)) := by
  simp only [caL, caV, CA.tens_comp_id, CA.comp_assoc]

set_option maxRecDepth 20000 in
noncomputable def algCC : PseudoAlgebra K C where
  m := m
  u := u
  assoc := assocC coalg adjΔ
  unitL := unitLC coalg adjΔ adjε
  unitR := unitRC coalg adjΔ adjε
  pentagon := by
    apply mk_inj
    repeat (first | rw [mk_vcomp] | rw [mk_eqToTwo] | rw [mk_lwhisker] | rw [mk_rwhisker] | rw [mk_tensTwo] | rw [mk_id2])
    rw [mk_assocC]
    rw [pieceTTl _ _ _ ?s1 ?t1 C, pieceLW (CA.ofAdj adjΔ) _ _ _ ?s2 ?t2 m rfl]
    rw [pieceTTr _ _ _ ?s3 ?t3 C, pieceLW (CA.ofAdj adjΔ) _ _ _ ?s4 ?t4 m rfl]
    rw [pieceRW _ _ (CA.comp (αi C (K.tensObj C C) C) (CA.tens (αi C C C) (CA.idA C))) _ ?s5 ?t5
      (K.comp1 (K.α C (K.tensObj C C) C) (K.tensHom (K.α C C C) (K.id1 C))) rfl]
    rw [pieceRW _ _ (CA.comp (CA.tens (CA.tens (CA.idA C) (CA.ofAdj adjΔ)) (CA.idA C))
      (CA.tens (αi C C C) (CA.idA C))) _ ?s6 ?t6
      (K.comp1 (K.tensHom (K.tensHom (K.id1 C) m) (K.id1 C)) (K.tensHom (K.α C C C) (K.id1 C))) rfl]
    rw [pieceRW _ _ (CA.tens (CA.tens (CA.ofAdj adjΔ) (CA.idA C)) (CA.idA C)) _ ?s7 ?t7
      (K.tensHom (K.tensHom m (K.id1 C)) (K.id1 C)) rfl]
    rw [pieceRW _ _ (CA.comp (CA.tens (CA.tens (CA.idA C) (CA.idA C)) (CA.ofAdj adjΔ))
      (αi (K.tensObj C C) C C)) _ ?s8 ?t8
      (K.comp1 (K.tensHom (K.tensHom (K.id1 C) (K.id1 C)) m) (K.α (K.tensObj C C) C C)) rfl]
    rw [E1, E2, E3]
    rw [chain_r _ _ _ _ ?c1, chain_r _ _ _ _ ?c2]
    rw [chain_step _ _ _ _ _ ?d1 ?d2 ?d3 ?d4 _ ?d5, chain_step _ _ _ _ _ ?d6 ?d7 ?d8 ?d9 _ ?d10,
      chain_step _ _ _ _ _ ?d11 ?d12 ?d13 ?d14 _ ?d15]
    rw [chain_l _ _ _ ?f1 ?f2 _ ?f3, chain_l _ _ _ ?f4 ?f5 _ ?f6]
    rw [E4, E5]
    congr 1
    have hP := congrArg (fun z => Cell.mk' (K.lwhisker
      (K.comp1 (K.αInv (K.tensObj C C) C C) (K.αInv C C (K.tensObj C C))) z)) coalg.pentagon
    simp only [K.lwhisker_vcomp, lwhisker_eqToTwo] at hP
    simp only [CA.comp, CA.tens, αi, CA.iso, CA.idA, CA.ofAdj]
    simp only [RW_LW, LW_LW, TT_ID_LW, TT_LW_ID]
    refine lr_from hP ?h1 ?h2 ?hZ1 ?hZ2
    case h1 =>
      have F3 : K.comp1 (K.comp1 (K.tensHom (K.αInv C C C) (K.id1 C)) (K.αInv C (K.tensObj C C) C))
          (K.tensHom (K.id1 C) (K.αInv C C C)) =
          K.comp1 (K.αInv (K.tensObj C C) C C) (K.αInv C C (K.tensObj C C)) := αInv_pentagon C
      have F1 : K.tensHom (K.αInv C C C) (K.id1 C) =
          K.comp1 (K.comp1 (K.αInv (K.tensObj C C) C C) (K.αInv C C (K.tensObj C C)))
            (K.comp1 (K.tensHom (K.id1 C) (K.α C C C)) (K.α C (K.tensObj C C) C)) := by
        rw [← F3]
        simp only [K.comp1_assoc, tensHom_comp1_assoc, K.αInv_α, K.id1_comp1, K.tensHom_id1,
          comp1_cancel (K.αInv_α _ _ _), K.comp1_id1]
      have F2 : K.comp1 (K.comp1 (K.tensHom (K.αInv C C C) (K.id1 C))
            (K.tensHom (K.tensHom (K.id1 C) coalg.Δ) (K.id1 C))) (K.αInv C C C) =
          K.comp1 (K.comp1 (K.αInv (K.tensObj C C) C C) (K.αInv C C (K.tensObj C C)))
            (K.comp1 (K.tensHom (K.id1 C) (K.α C C C)) (K.tensHom (K.id1 C) (K.tensHom coalg.Δ (K.id1 C)))) := by
        rw [← F3]
        simp only [K.comp1_assoc]
        congr 1
        rw [tensHom_comp1_assoc, K.αInv_α, K.id1_comp1, K.tensHom_id1, K.id1_comp1, αInv_nat1]
      rw [F3, F2, F1]
      rw [VV_assoc _ _ _ ?qa1 ?qa2, VV_assoc _ _ _ ?qa3 ?qa4]
      rw [mk_vcomp, mk_vcomp]
      rw [VV_E_skip _ _ _ ?qb1 ?qb2]
      rw [mk_lwhisker, mk_rwhisker, mk_tensTwo, mk_id2]
      rw [VV_cancel (LW_pair_cancel _ _ _ (RW_TT_ID_cancel _ coalg.coassoc _) rfl) ?qc1 ?qc2]
      rw [VV_ID_mid ?qd1, mk_vcomp, mk_vcomp, VV_E_skip _ _ _ ?qe1 ?qe2]
      rw [mk_lwhisker, mk_lwhisker, mk_lwhisker]
      simp only [LW_LW, K.comp1_assoc]
      rw [VV_cancel (LW_pair_cancel _ _ _ (iso_cancel coalg.coassoc) rfl) ?qf1 ?qf2]
      rw [VV_ID_mid ?qg1, mk_vcomp, mk_vcomp, VV_E_skip _ _ _ ?qh1 ?qh2]
      rw [mk_lwhisker, mk_lwhisker, mk_lwhisker, mk_rwhisker, mk_tensTwo, mk_id2]
      simp only [LW_LW, K.comp1_assoc]
      rw [VV_cancel (LW_pair_cancel _ _ _ (RW_TT_cancel_ID _ coalg.coassoc _) rfl) ?qi1 ?qi2]
      rw [VV_IDl ?qj1, mk_eqToTwo]
      all_goals first
        | (apply ID_congr; simp (disch := simp [K.comp1_assoc, K.comp1_id1, K.id1_comp1]) [K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1]; done)
        | (simp (disch := simp [K.comp1_assoc, K.comp1_id1, K.id1_comp1]) [K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1]; done)
        | skip
      all_goals (try apply ID_congr)
      all_goals (try simp (disch := simp [K.comp1_assoc, K.comp1_id1, K.id1_comp1, tensHom_comp1_assoc, K.tensHom_comp1, comp1_cancel (K.αInv_α _ _ _), K.αInv_α]) [K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, K.tensHom_id1])
      · rw [tgt_VV]
        · simp [K.comp1_assoc, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, K.tensHom_id1, comp1_cancel (K.αInv_α _ _ _), K.αInv_α]
        · simp [K.comp1_assoc, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, K.tensHom_id1, comp1_cancel (K.αInv_α _ _ _), K.αInv_α, αInv_nat1_assoc]
      · congr 2
        have hsplit : K.tensHom (K.comp1 (K.tensHom (K.id1 C) coalg.Δ) coalg.Δ) (K.id1 C) =
            K.comp1 (K.tensHom (K.tensHom (K.id1 C) coalg.Δ) (K.id1 C)) (K.tensHom coalg.Δ (K.id1 C)) := by
          rw [K.tensHom_comp1, K.id1_comp1]
        rw [hsplit, K.comp1_assoc, ← K.comp1_assoc (K.α C (K.tensObj C C) C) (K.tensHom (K.tensHom (K.id1 C) coalg.Δ) (K.id1 C)), K.α_nat1]
        simp only [K.comp1_assoc, tensHom_comp1_assoc, K.id1_comp1]
    case h2 =>
      rw [mk_vcomp, mk_vcomp, mk_vcomp, mk_eqToTwo, mk_eqToTwo]
      rw [mk_lwhisker, mk_lwhisker, mk_lwhisker, mk_lwhisker, mk_lwhisker]
      simp only [LW_LW, K.comp1_assoc]
      rw [VV_IDr ?r1, VV_ID_mid ?r2]
      rw [VV_assoc _ _ _ ?r3 ?r4, VV_cancel (LW_pair_cancel' _ _ ?r5 coalg.coassoc) ?r6 ?r7, VV_ID_mid ?r8,
        LW_pair_cancel' _ _ ?r9 coalg.coassoc]
      all_goals (try apply ID_congr)
      all_goals (try simp (disch := simp [K.comp1_assoc, K.comp1_id1, K.id1_comp1, tensHom_comp1_assoc, K.tensHom_comp1, K.tensHom_id1, comp1_cancel (K.αInv_α _ _ _), K.αInv_α, αInv_nat1_assoc]) [K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, K.tensHom_id1, αInv_nat1_assoc])
      all_goals (try simp only [K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, ← K.tensHom_id1, α_push, α_push0, αInv_push, αInv_push0])
      · have hs : K.tensHom (K.id1 C) (K.comp1 (K.αInv C C C) (K.comp1 (K.tensHom (K.id1 C) coalg.Δ) coalg.Δ)) =
            K.comp1 (K.tensHom (K.id1 C) (K.αInv C C C)) (K.comp1 (K.tensHom (K.id1 C) (K.tensHom (K.id1 C) coalg.Δ))
              (K.tensHom (K.id1 C) coalg.Δ)) := by
          simp only [K.tensHom_comp1, K.id1_comp1]
        rw [hs]
        simp only [K.comp1_assoc]
        rw [αInv_pent_assoc, αInv_push]
      all_goals (try simp only [tensHom_idid_comp, comp_tensHom_idid])


    all_goals (try simp (disch := simp [K.comp1_assoc, K.comp1_id1, K.id1_comp1, tensHom_comp1_assoc, K.tensHom_comp1, K.tensHom_id1, comp1_cancel (K.αInv_α _ _ _), K.αInv_α, αInv_nat1_assoc, caL, caR, CA.comp, CA.tens, CA.ofAdj, αi, CA.iso, CA.idA]) [caL, caR, CA.comp, CA.tens, CA.ofAdj, αi, CA.iso, CA.idA, K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, K.tensHom_id1, αInv_nat1_assoc]; done)
    all_goals (first | (simp (disch := simp [caL, caR, caU, caV, CA.comp, CA.tens, CA.ofAdj, αi, lui, ρi, CA.iso, CA.idA, K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, K.tensHom_id1, αInv_nat1_assoc]) [caL, caR, caU, caV, CA.comp, CA.tens, CA.ofAdj, αi, lui, ρi, CA.iso, CA.idA, K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, K.tensHom_id1, αInv_nat1_assoc]; done) | (simp (disch := simp [caL, caR, caU, caV, CA.comp, CA.tens, CA.ofAdj, αi, lui, ρi, CA.iso, CA.idA, K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, ← K.tensHom_id1, tensHom_idid_comp, comp_tensHom_idid, α_push, α_push0, αInv_push, αInv_push0]) [caL, caR, caU, caV, CA.comp, CA.tens, CA.ofAdj, αi, lui, ρi, CA.iso, CA.idA, K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, ← K.tensHom_id1, tensHom_idid_comp, comp_tensHom_idid, α_push, α_push0, αInv_push, αInv_push0]; done) | (simp (disch := simp [caL, caR, caU, caV, CA.comp, CA.tens, CA.ofAdj, αi, lui, ρi, CA.iso, CA.idA, K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, K.tensHom_id1, αInv_nat1_assoc, α_nat1_assoc, K.α_nat1, αInv_nat1]) [caL, caR, caU, caV, CA.comp, CA.tens, CA.ofAdj, αi, lui, ρi, CA.iso, CA.idA, K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, K.tensHom_id1, αInv_nat1_assoc, α_nat1_assoc, K.α_nat1, αInv_nat1]; done) | skip)
    all_goals (try simp (disch := simp [caL, caR, caU, caV, CA.comp, CA.tens, CA.ofAdj, αi, lui, ρi, CA.iso, CA.idA, K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, K.tensHom_id1, αInv_nat1_assoc]) [caL, caR, caU, caV, CA.comp, CA.tens, CA.ofAdj, αi, lui, ρi, CA.iso, CA.idA, K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, K.tensHom_id1, αInv_nat1_assoc])
    case hZ2 =>
      rw [split_r (K.αInv C C C)]
      simp only [K.comp1_assoc]
      rw [αInv_pent_assoc]
    case d8 =>
      rw [split_l (K.αInv C C C), K.comp1_assoc]
      congr 1
      rw [← K.comp1_assoc (K.tensHom (K.tensHom (K.id1 C) coalg.Δ) (K.id1 C)), αInv_nat1, K.comp1_assoc,
        ← K.comp1_assoc (K.tensHom (K.id1 C) (K.tensHom coalg.Δ (K.id1 C))), K.tensHom_comp1, K.id1_comp1]
    case d1 =>
      rw [split_l (K.αInv C C C), K.comp1_assoc]
      congr 1
      rw [← K.comp1_assoc (K.tensHom (K.tensHom (K.id1 C) coalg.Δ) (K.id1 C)), αInv_nat1, K.comp1_assoc,
        ← K.comp1_assoc (K.tensHom (K.id1 C) (K.tensHom coalg.Δ (K.id1 C))), K.tensHom_comp1, K.id1_comp1]
    case d10 =>
      rw [split_l _ (K.α C C C)]
      try simp only [K.comp1_assoc]
      rw [α_nat1_assoc (K.id1 C) m (K.id1 C), tensHom_comp1_assoc, K.id1_comp1]
    case f2 =>
      rw [tgt_VV ?fa, tgt_VV ?fb]
      all_goals (try simp (disch := simp [caL, caR, caU, caV, CA.comp, CA.tens, CA.ofAdj, αi, lui, ρi, CA.iso, CA.idA, K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, K.tensHom_id1, αInv_nat1_assoc]) [caL, caR, caU, caV, CA.comp, CA.tens, CA.ofAdj, αi, lui, ρi, CA.iso, CA.idA, K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, K.tensHom_id1, αInv_nat1_assoc])
      case fa =>
        symm
        rw [split_l (K.αInv C C C), K.comp1_assoc]
        congr 1
        rw [← K.comp1_assoc (K.tensHom (K.tensHom (K.id1 C) coalg.Δ) (K.id1 C)), αInv_nat1, K.comp1_assoc,
          ← K.comp1_assoc (K.tensHom (K.id1 C) (K.tensHom coalg.Δ (K.id1 C))), K.tensHom_comp1, K.id1_comp1]


  triangle := by
    apply mk_inj
    repeat (first | rw [mk_vcomp] | rw [mk_eqToTwo] | rw [mk_lwhisker] | rw [mk_rwhisker] | rw [mk_tensTwo] | rw [mk_id2])
    rw [mk_assocC, mk_unitLC, mk_unitRC]
    rw [pieceTTr (lui C) (caU coalg adjΔ adjε) _ ?Ts1 ?Tt1 C]
    rw [pieceRW _ _ (αi C K.tensUnit C) _ ?Ts2 ?Tt2 (K.α C K.tensUnit C) rfl]
    rw [pieceLW (CA.ofAdj adjΔ) _ _ _ ?Ts3 ?Tt3 m rfl]
    rw [pieceRW _ _ (CA.tens (CA.tens (CA.idA C) (CA.ofAdj adjε)) (CA.idA C)) _ ?Ts4 ?Tt4
      (K.tensHom (K.tensHom (K.id1 C) u) (K.id1 C)) rfl]
    rw [pieceTTl (ρi C) (caV coalg adjΔ adjε) _ ?Ts5 ?Tt5 C, pieceLW (CA.ofAdj adjΔ) _ _ _ ?Ts6 ?Tt6 m rfl]
    rw [E6]
    rw [chain_step _ _ _ _ _ ?Td1 ?Td2 ?Td3 ?Td4 _ ?Td5, chain_l _ _ _ ?Tf1 ?Tf2 _ ?Tf3, chain_r _ _ _ _ ?Tc1]
    rw [E7, E8]
    congr 1
    case e_σ =>
      have hP := congrArg (fun z => Cell.mk' (K.lwhisker
        (K.comp1 (K.αInv C K.tensUnit C) (K.tensHom (K.id1 C) (K.luInv C))) z)) coalg.triangle
      simp only [K.lwhisker_vcomp, lwhisker_eqToTwo] at hP
      simp only [CA.comp, CA.tens, αi, CA.iso, CA.idA, CA.ofAdj]
      simp only [RW_LW, LW_LW, TT_ID_LW, TT_LW_ID, K.comp1_assoc]
      refine lr_from hP ?Th1 ?Th2 ?ThZ1 ?ThZ2
      case Th1 =>
        rw [mk_vcomp, mk_vcomp, mk_vcomp, mk_eqToTwo, mk_eqToTwo]
        rw [mk_lwhisker, mk_lwhisker, mk_lwhisker, mk_lwhisker, mk_rwhisker, mk_tensTwo, mk_id2]
        simp only [LW_LW, K.comp1_assoc]
        rw [VV_IDr ?Ta1, VV_ID_mid ?Ta2, VV_assoc _ _ _ ?Ta3 ?Ta4]
        rw [VV_cancel (LW_pair _ _ rfl _ _ (RW_TT_ID_cancel _ coalg.counitL _) rfl) ?Ta5 ?Ta6]
        rw [VV_ID_mid ?Ta7, LW_pair _ _ ?Ta8 _ _ (iso_cancel coalg.coassoc) rfl]
        case Ta1 =>
          simp only [src_LW, src_mk, K.comp1_assoc]
          congr 2
          rw [α_push (K.id1 C) coalg.ε (K.id1 C), ← K.comp1_assoc (K.tensHom (K.id1 C) (K.lu C)), K.triangle1]
        all_goals (try apply ID_congr)
        all_goals (first | (simp (disch := simp [caL, caR, caU, caV, CA.comp, CA.tens, CA.ofAdj, αi, lui, ρi, CA.iso, CA.idA, K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, comp1_cancel (K.luInv_lu _), comp1_cancel (K.lu_luInv _), K.luInv_lu, K.lu_luInv, comp1_cancel (K.ρInv_ρ _), comp1_cancel (K.ρ_ρInv _), K.ρInv_ρ, K.ρ_ρInv, K.tensHom_id1, αInv_nat1_assoc]) [caL, caR, caU, caV, CA.comp, CA.tens, CA.ofAdj, αi, lui, ρi, CA.iso, CA.idA, K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, comp1_cancel (K.luInv_lu _), comp1_cancel (K.lu_luInv _), K.luInv_lu, K.lu_luInv, comp1_cancel (K.ρInv_ρ _), comp1_cancel (K.ρ_ρInv _), K.ρInv_ρ, K.ρ_ρInv, K.tensHom_id1, αInv_nat1_assoc]; done) | (simp (disch := simp [caL, caR, caU, caV, CA.comp, CA.tens, CA.ofAdj, αi, lui, ρi, CA.iso, CA.idA, K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, comp1_cancel (K.luInv_lu _), comp1_cancel (K.lu_luInv _), K.luInv_lu, K.lu_luInv, comp1_cancel (K.ρInv_ρ _), comp1_cancel (K.ρ_ρInv _), K.ρInv_ρ, K.ρ_ρInv, ← K.tensHom_id1, tensHom_idid_comp, comp_tensHom_idid, α_push, α_push0, αInv_push, αInv_push0]) [caL, caR, caU, caV, CA.comp, CA.tens, CA.ofAdj, αi, lui, ρi, CA.iso, CA.idA, K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, comp1_cancel (K.luInv_lu _), comp1_cancel (K.lu_luInv _), K.luInv_lu, K.lu_luInv, comp1_cancel (K.ρInv_ρ _), comp1_cancel (K.ρ_ρInv _), K.ρInv_ρ, K.ρ_ρInv, ← K.tensHom_id1, tensHom_idid_comp, comp_tensHom_idid, α_push, α_push0, αInv_push, αInv_push0]; done) | (simp (disch := simp [caL, caR, caU, caV, CA.comp, CA.tens, CA.ofAdj, αi, lui, ρi, CA.iso, CA.idA, K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, comp1_cancel (K.luInv_lu _), comp1_cancel (K.lu_luInv _), K.luInv_lu, K.lu_luInv, comp1_cancel (K.ρInv_ρ _), comp1_cancel (K.ρ_ρInv _), K.ρInv_ρ, K.ρ_ρInv, K.tensHom_id1, αInv_nat1_assoc, α_nat1_assoc, K.α_nat1, αInv_nat1]) [caL, caR, caU, caV, CA.comp, CA.tens, CA.ofAdj, αi, lui, ρi, CA.iso, CA.idA, K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, comp1_cancel (K.luInv_lu _), comp1_cancel (K.lu_luInv _), K.luInv_lu, K.lu_luInv, comp1_cancel (K.ρInv_ρ _), comp1_cancel (K.ρ_ρInv _), K.ρInv_ρ, K.ρ_ρInv, K.tensHom_id1, αInv_nat1_assoc, α_nat1_assoc, K.α_nat1, αInv_nat1]; done) | skip)
        all_goals (first | (simp (disch := simp [caL, caR, caU, caV, CA.comp, CA.tens, CA.ofAdj, αi, lui, ρi, CA.iso, CA.idA, K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, comp1_cancel (K.luInv_lu _), comp1_cancel (K.lu_luInv _), K.luInv_lu, K.lu_luInv, comp1_cancel (K.ρInv_ρ _), comp1_cancel (K.ρ_ρInv _), K.ρInv_ρ, K.ρ_ρInv, triInv, triInv_assoc, K.tensHom_id1, αInv_nat1_assoc]) [caL, caR, caU, caV, CA.comp, CA.tens, CA.ofAdj, αi, lui, ρi, CA.iso, CA.idA, K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, comp1_cancel (K.luInv_lu _), comp1_cancel (K.lu_luInv _), K.luInv_lu, K.lu_luInv, comp1_cancel (K.ρInv_ρ _), comp1_cancel (K.ρ_ρInv _), K.ρInv_ρ, K.ρ_ρInv, triInv, triInv_assoc, K.tensHom_id1, αInv_nat1_assoc]; done) | (simp (disch := simp [caL, caR, caU, caV, CA.comp, CA.tens, CA.ofAdj, αi, lui, ρi, CA.iso, CA.idA, K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, comp1_cancel (K.luInv_lu _), comp1_cancel (K.lu_luInv _), K.luInv_lu, K.lu_luInv, comp1_cancel (K.ρInv_ρ _), comp1_cancel (K.ρ_ρInv _), K.ρInv_ρ, K.ρ_ρInv, triInv, triInv_assoc, ← K.tensHom_id1, tensHom_idid_comp, comp_tensHom_idid, α_push, α_push0, αInv_push, αInv_push0]) [caL, caR, caU, caV, CA.comp, CA.tens, CA.ofAdj, αi, lui, ρi, CA.iso, CA.idA, K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, comp1_cancel (K.luInv_lu _), comp1_cancel (K.lu_luInv _), K.luInv_lu, K.lu_luInv, comp1_cancel (K.ρInv_ρ _), comp1_cancel (K.ρ_ρInv _), K.ρInv_ρ, K.ρ_ρInv, triInv, triInv_assoc, ← K.tensHom_id1, tensHom_idid_comp, comp_tensHom_idid, α_push, α_push0, αInv_push, αInv_push0]; done) | (simp (disch := simp [caL, caR, caU, caV, CA.comp, CA.tens, CA.ofAdj, αi, lui, ρi, CA.iso, CA.idA, K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, comp1_cancel (K.luInv_lu _), comp1_cancel (K.lu_luInv _), K.luInv_lu, K.lu_luInv, comp1_cancel (K.ρInv_ρ _), comp1_cancel (K.ρ_ρInv _), K.ρInv_ρ, K.ρ_ρInv, triInv, triInv_assoc, K.tensHom_id1, αInv_nat1_assoc, α_nat1_assoc, K.α_nat1, αInv_nat1]) [caL, caR, caU, caV, CA.comp, CA.tens, CA.ofAdj, αi, lui, ρi, CA.iso, CA.idA, K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, comp1_cancel (K.luInv_lu _), comp1_cancel (K.lu_luInv _), K.luInv_lu, K.lu_luInv, comp1_cancel (K.ρInv_ρ _), comp1_cancel (K.ρ_ρInv _), K.ρInv_ρ, K.ρ_ρInv, triInv, triInv_assoc, K.tensHom_id1, αInv_nat1_assoc, α_nat1_assoc, K.α_nat1, αInv_nat1]; done) | skip)
      case Th2 =>
        rw [mk_vcomp, mk_eqToTwo, mk_lwhisker, mk_rwhisker, mk_tensTwo, mk_id2]
        rw [VV_IDr ?Tb1, LW_pair _ _ (triInv C) _ _ (RW_TT_cancel_ID' _ coalg.counitR _) rfl]
        all_goals (try apply ID_congr)
        all_goals (first | (simp (disch := simp [caL, caR, caU, caV, CA.comp, CA.tens, CA.ofAdj, αi, lui, ρi, CA.iso, CA.idA, K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, comp1_cancel (K.luInv_lu _), comp1_cancel (K.lu_luInv _), K.luInv_lu, K.lu_luInv, comp1_cancel (K.ρInv_ρ _), comp1_cancel (K.ρ_ρInv _), K.ρInv_ρ, K.ρ_ρInv, triInv, triInv_assoc, K.tensHom_id1, αInv_nat1_assoc]) [caL, caR, caU, caV, CA.comp, CA.tens, CA.ofAdj, αi, lui, ρi, CA.iso, CA.idA, K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, comp1_cancel (K.luInv_lu _), comp1_cancel (K.lu_luInv _), K.luInv_lu, K.lu_luInv, comp1_cancel (K.ρInv_ρ _), comp1_cancel (K.ρ_ρInv _), K.ρInv_ρ, K.ρ_ρInv, triInv, triInv_assoc, K.tensHom_id1, αInv_nat1_assoc]; done) | (simp (disch := simp [caL, caR, caU, caV, CA.comp, CA.tens, CA.ofAdj, αi, lui, ρi, CA.iso, CA.idA, K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, comp1_cancel (K.luInv_lu _), comp1_cancel (K.lu_luInv _), K.luInv_lu, K.lu_luInv, comp1_cancel (K.ρInv_ρ _), comp1_cancel (K.ρ_ρInv _), K.ρInv_ρ, K.ρ_ρInv, triInv, triInv_assoc, ← K.tensHom_id1, tensHom_idid_comp, comp_tensHom_idid, α_push, α_push0, αInv_push, αInv_push0]) [caL, caR, caU, caV, CA.comp, CA.tens, CA.ofAdj, αi, lui, ρi, CA.iso, CA.idA, K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, comp1_cancel (K.luInv_lu _), comp1_cancel (K.lu_luInv _), K.luInv_lu, K.lu_luInv, comp1_cancel (K.ρInv_ρ _), comp1_cancel (K.ρ_ρInv _), K.ρInv_ρ, K.ρ_ρInv, triInv, triInv_assoc, ← K.tensHom_id1, tensHom_idid_comp, comp_tensHom_idid, α_push, α_push0, αInv_push, αInv_push0]; done) | (simp (disch := simp [caL, caR, caU, caV, CA.comp, CA.tens, CA.ofAdj, αi, lui, ρi, CA.iso, CA.idA, K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, comp1_cancel (K.luInv_lu _), comp1_cancel (K.lu_luInv _), K.luInv_lu, K.lu_luInv, comp1_cancel (K.ρInv_ρ _), comp1_cancel (K.ρ_ρInv _), K.ρInv_ρ, K.ρ_ρInv, triInv, triInv_assoc, K.tensHom_id1, αInv_nat1_assoc, α_nat1_assoc, K.α_nat1, αInv_nat1]) [caL, caR, caU, caV, CA.comp, CA.tens, CA.ofAdj, αi, lui, ρi, CA.iso, CA.idA, K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, comp1_cancel (K.luInv_lu _), comp1_cancel (K.lu_luInv _), K.luInv_lu, K.lu_luInv, comp1_cancel (K.ρInv_ρ _), comp1_cancel (K.ρ_ρInv _), K.ρInv_ρ, K.ρ_ρInv, triInv, triInv_assoc, K.tensHom_id1, αInv_nat1_assoc, α_nat1_assoc, K.α_nat1, αInv_nat1]; done) | skip)
      all_goals (first | (simp (disch := simp [caL, caR, caU, caV, CA.comp, CA.tens, CA.ofAdj, αi, lui, ρi, CA.iso, CA.idA, K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, comp1_cancel (K.luInv_lu _), comp1_cancel (K.lu_luInv _), K.luInv_lu, K.lu_luInv, comp1_cancel (K.ρInv_ρ _), comp1_cancel (K.ρ_ρInv _), K.ρInv_ρ, K.ρ_ρInv, triInv, triInv_assoc, K.tensHom_id1, αInv_nat1_assoc]) [caL, caR, caU, caV, CA.comp, CA.tens, CA.ofAdj, αi, lui, ρi, CA.iso, CA.idA, K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, comp1_cancel (K.luInv_lu _), comp1_cancel (K.lu_luInv _), K.luInv_lu, K.lu_luInv, comp1_cancel (K.ρInv_ρ _), comp1_cancel (K.ρ_ρInv _), K.ρInv_ρ, K.ρ_ρInv, triInv, triInv_assoc, K.tensHom_id1, αInv_nat1_assoc]; done) | (simp (disch := simp [caL, caR, caU, caV, CA.comp, CA.tens, CA.ofAdj, αi, lui, ρi, CA.iso, CA.idA, K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, comp1_cancel (K.luInv_lu _), comp1_cancel (K.lu_luInv _), K.luInv_lu, K.lu_luInv, comp1_cancel (K.ρInv_ρ _), comp1_cancel (K.ρ_ρInv _), K.ρInv_ρ, K.ρ_ρInv, triInv, triInv_assoc, ← K.tensHom_id1, tensHom_idid_comp, comp_tensHom_idid, α_push, α_push0, αInv_push, αInv_push0]) [caL, caR, caU, caV, CA.comp, CA.tens, CA.ofAdj, αi, lui, ρi, CA.iso, CA.idA, K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, comp1_cancel (K.luInv_lu _), comp1_cancel (K.lu_luInv _), K.luInv_lu, K.lu_luInv, comp1_cancel (K.ρInv_ρ _), comp1_cancel (K.ρ_ρInv _), K.ρInv_ρ, K.ρ_ρInv, triInv, triInv_assoc, ← K.tensHom_id1, tensHom_idid_comp, comp_tensHom_idid, α_push, α_push0, αInv_push, αInv_push0]; done) | (simp (disch := simp [caL, caR, caU, caV, CA.comp, CA.tens, CA.ofAdj, αi, lui, ρi, CA.iso, CA.idA, K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, comp1_cancel (K.luInv_lu _), comp1_cancel (K.lu_luInv _), K.luInv_lu, K.lu_luInv, comp1_cancel (K.ρInv_ρ _), comp1_cancel (K.ρ_ρInv _), K.ρInv_ρ, K.ρ_ρInv, triInv, triInv_assoc, K.tensHom_id1, αInv_nat1_assoc, α_nat1_assoc, K.α_nat1, αInv_nat1]) [caL, caR, caU, caV, CA.comp, CA.tens, CA.ofAdj, αi, lui, ρi, CA.iso, CA.idA, K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, comp1_cancel (K.luInv_lu _), comp1_cancel (K.lu_luInv _), K.luInv_lu, K.lu_luInv, comp1_cancel (K.ρInv_ρ _), comp1_cancel (K.ρ_ρInv _), K.ρInv_ρ, K.ρ_ρInv, triInv, triInv_assoc, K.tensHom_id1, αInv_nat1_assoc, α_nat1_assoc, K.α_nat1, αInv_nat1]; done) | skip)
    all_goals (first | (simp (disch := simp [caL, caR, caU, caV, CA.comp, CA.tens, CA.ofAdj, αi, lui, ρi, CA.iso, CA.idA, K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, comp1_cancel (K.luInv_lu _), comp1_cancel (K.lu_luInv _), K.luInv_lu, K.lu_luInv, comp1_cancel (K.ρInv_ρ _), comp1_cancel (K.ρ_ρInv _), K.ρInv_ρ, K.ρ_ρInv, triInv, triInv_assoc, K.tensHom_id1, αInv_nat1_assoc]) [caL, caR, caU, caV, CA.comp, CA.tens, CA.ofAdj, αi, lui, ρi, CA.iso, CA.idA, K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, comp1_cancel (K.luInv_lu _), comp1_cancel (K.lu_luInv _), K.luInv_lu, K.lu_luInv, comp1_cancel (K.ρInv_ρ _), comp1_cancel (K.ρ_ρInv _), K.ρInv_ρ, K.ρ_ρInv, triInv, triInv_assoc, K.tensHom_id1, αInv_nat1_assoc]; done) | (simp (disch := simp [caL, caR, caU, caV, CA.comp, CA.tens, CA.ofAdj, αi, lui, ρi, CA.iso, CA.idA, K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, comp1_cancel (K.luInv_lu _), comp1_cancel (K.lu_luInv _), K.luInv_lu, K.lu_luInv, comp1_cancel (K.ρInv_ρ _), comp1_cancel (K.ρ_ρInv _), K.ρInv_ρ, K.ρ_ρInv, triInv, triInv_assoc, ← K.tensHom_id1, tensHom_idid_comp, comp_tensHom_idid, α_push, α_push0, αInv_push, αInv_push0]) [caL, caR, caU, caV, CA.comp, CA.tens, CA.ofAdj, αi, lui, ρi, CA.iso, CA.idA, K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, comp1_cancel (K.luInv_lu _), comp1_cancel (K.lu_luInv _), K.luInv_lu, K.lu_luInv, comp1_cancel (K.ρInv_ρ _), comp1_cancel (K.ρ_ρInv _), K.ρInv_ρ, K.ρ_ρInv, triInv, triInv_assoc, ← K.tensHom_id1, tensHom_idid_comp, comp_tensHom_idid, α_push, α_push0, αInv_push, αInv_push0]; done) | (simp (disch := simp [caL, caR, caU, caV, CA.comp, CA.tens, CA.ofAdj, αi, lui, ρi, CA.iso, CA.idA, K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, comp1_cancel (K.luInv_lu _), comp1_cancel (K.lu_luInv _), K.luInv_lu, K.lu_luInv, comp1_cancel (K.ρInv_ρ _), comp1_cancel (K.ρ_ρInv _), K.ρInv_ρ, K.ρ_ρInv, triInv, triInv_assoc, K.tensHom_id1, αInv_nat1_assoc, α_nat1_assoc, K.α_nat1, αInv_nat1]) [caL, caR, caU, caV, CA.comp, CA.tens, CA.ofAdj, αi, lui, ρi, CA.iso, CA.idA, K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, comp1_cancel (K.luInv_lu _), comp1_cancel (K.lu_luInv _), K.luInv_lu, K.lu_luInv, comp1_cancel (K.ρInv_ρ _), comp1_cancel (K.ρ_ρInv _), K.ρInv_ρ, K.ρ_ρInv, triInv, triInv_assoc, K.tensHom_id1, αInv_nat1_assoc, α_nat1_assoc, K.α_nat1, αInv_nat1]; done) | skip)

end algC

section algD

variable {K : MonoidalTwoCat}

def TwoIso.vc {A B : K.Obj} {f g h : K.Hom A B} (j : TwoIso K g h) (i : TwoIso K f g) : TwoIso K f h where
  hom := K.vcomp j.hom i.hom
  inv := K.vcomp i.inv j.inv
  hom_inv := by rw [K.vcomp_assoc, ← K.vcomp_assoc i.hom, i.hom_inv, K.id2_vcomp, j.hom_inv]
  inv_hom := by rw [K.vcomp_assoc, ← K.vcomp_assoc j.inv, j.inv_hom, K.id2_vcomp, i.inv_hom]

def TwoIso.lw {A B C : K.Obj} (P : K.Hom B C) {f g : K.Hom A B} (i : TwoIso K f g) :
    TwoIso K (K.comp1 P f) (K.comp1 P g) where
  hom := K.lwhisker P i.hom
  inv := K.lwhisker P i.inv
  hom_inv := by rw [← K.lwhisker_vcomp, i.hom_inv, K.lwhisker_id2]
  inv_hom := by rw [← K.lwhisker_vcomp, i.inv_hom, K.lwhisker_id2]

def TwoIso.rw {A B C : K.Obj} {f g : K.Hom B C} (i : TwoIso K f g) (Q : K.Hom A B) :
    TwoIso K (K.comp1 f Q) (K.comp1 g Q) where
  hom := K.rwhisker i.hom Q
  inv := K.rwhisker i.inv Q
  hom_inv := by rw [← K.rwhisker_vcomp, i.hom_inv, K.rwhisker_id2]
  inv_hom := by rw [← K.rwhisker_vcomp, i.inv_hom, K.rwhisker_id2]

def TwoIso.tt {A₁ A₂ B₁ B₂ : K.Obj} {f₁ g₁ : K.Hom A₁ B₁} {f₂ g₂ : K.Hom A₂ B₂}
    (i : TwoIso K f₁ g₁) (j : TwoIso K f₂ g₂) : TwoIso K (K.tensHom f₁ f₂) (K.tensHom g₁ g₂) where
  hom := K.tensTwo i.hom j.hom
  inv := K.tensTwo i.inv j.inv
  hom_inv := by rw [← K.tensTwo_vcomp, i.hom_inv, j.hom_inv, K.tensTwo_id2]
  inv_hom := by rw [← K.tensTwo_vcomp, i.inv_hom, j.inv_hom, K.tensTwo_id2]

def TwoIso.idI {A B : K.Obj} (f : K.Hom A B) : TwoIso K f f where
  hom := K.id2 f
  inv := K.id2 f
  hom_inv := K.id2_vcomp _
  inv_hom := K.id2_vcomp _

def TwoIso.ofEq {A B : K.Obj} {f g : K.Hom A B} (h : f = g) : TwoIso K f g where
  hom := eqToTwo h
  inv := eqToTwo h.symm
  hom_inv := by subst h; exact K.id2_vcomp _
  inv_hom := by subst h; exact K.id2_vcomp _

def reflectIso {D C X : K.Obj} {ι : K.Hom D C} (ff : FullyFaithfulData K ι) {f g : K.Hom X D}
    (θ : TwoIso K (K.comp1 ι f) (K.comp1 ι g)) : TwoIso K f g where
  hom := ff.reflect θ.hom
  inv := ff.reflect θ.inv
  hom_inv := by
    rw [← ff.reflect_lwhisker (K.vcomp _ _), K.lwhisker_vcomp, ff.lwhisker_reflect, ff.lwhisker_reflect,
      θ.hom_inv, ← K.lwhisker_id2, ff.reflect_lwhisker]
  inv_hom := by
    rw [← ff.reflect_lwhisker (K.vcomp _ _), K.lwhisker_vcomp, ff.lwhisker_reflect, ff.lwhisker_reflect,
      θ.inv_hom, ← K.lwhisker_id2, ff.reflect_lwhisker]

theorem eqToTwo_cancel {A B : K.Obj} {f g h : K.Hom A B} (e : f = g) (x : K.TwoHom h f) :
    K.vcomp (eqToTwo e.symm) (K.vcomp (eqToTwo e) x) = x := by
  subst e; rw [← K.vcomp_assoc]; exact (congrArg (fun z => K.vcomp z x) (K.id2_vcomp _)).trans (K.id2_vcomp _)

theorem eqToTwo_left_inj {A B : K.Obj} {f g h : K.Hom A B} (e : f = g) (x y : K.TwoHom h f)
    (hxy : K.vcomp (eqToTwo e) x = K.vcomp (eqToTwo e) y) : x = y := by
  subst e; simpa [eqToTwo, K.id2_vcomp] using hxy

theorem ff_inj {D C X : K.Obj} {ι : K.Hom D C} (ff : FullyFaithfulData K ι) {f g : K.Hom X D}
    (a b : K.TwoHom f g) (h : K.lwhisker ι a = K.lwhisker ι b) : a = b := by
  rw [← ff.reflect_lwhisker a, h, ff.reflect_lwhisker]

variable {C D : K.Obj} (algC : PseudoAlgebra K C) {ι : K.Hom D C} (ff : FullyFaithfulData K ι)
  {mD : K.Hom (K.tensObj D D) D} {uD : K.Hom K.tensUnit D}
  (pm : TwoIso K (K.comp1 ι mD) (K.comp1 algC.m (K.tensHom ι ι)))
  (pu : TwoIso K (K.comp1 ι uD) algC.u)

theorem lu_nat1_assoc {A B Z : K.Obj} (f : K.Hom A B) (X : K.Hom Z (K.tensObj K.tensUnit A)) :
    K.comp1 (K.lu B) (K.comp1 (K.tensHom (K.id1 K.tensUnit) f) X) = K.comp1 f (K.comp1 (K.lu A) X) := by
  rw [← K.comp1_assoc, K.lu_nat1, K.comp1_assoc]

theorem ρ_nat1_assoc {A B Z : K.Obj} (f : K.Hom A B) (X : K.Hom Z (K.tensObj A K.tensUnit)) :
    K.comp1 (K.ρ B) (K.comp1 (K.tensHom f (K.id1 K.tensUnit)) X) = K.comp1 f (K.comp1 (K.ρ A) X) := by
  rw [← K.comp1_assoc, K.ρ_nat1, K.comp1_assoc]

theorem αM1 {A B C A' B' C' E Z : K.Obj} (f : K.Hom A A') (g : K.Hom B B') (h : K.Hom C C')
    (Y : K.Hom E (K.tensObj A B)) (X : K.Hom Z (K.tensObj E C)) :
    K.comp1 (K.α A' B' C') (K.comp1 (K.tensHom (K.comp1 (K.tensHom f g) Y) h) X) =
    K.comp1 (K.tensHom f (K.tensHom g h)) (K.comp1 (K.α A B C) (K.comp1 (K.tensHom Y (K.id1 C)) X)) := by
  rw [← K.comp1_id1 h, ← K.tensHom_comp1, ← K.comp1_assoc (K.α A' B' C'), ← K.comp1_assoc (K.α A' B' C'),
    K.α_nat1, K.comp1_assoc, K.comp1_assoc, K.comp1_id1]

theorem αM1' {A B C A' B' C' E : K.Obj} (f : K.Hom A A') (g : K.Hom B B') (h : K.Hom C C')
    (Y : K.Hom E (K.tensObj A B)) :
    K.comp1 (K.α A' B' C') (K.tensHom (K.comp1 (K.tensHom f g) Y) h) =
    K.comp1 (K.tensHom f (K.tensHom g h)) (K.comp1 (K.α A B C) (K.tensHom Y (K.id1 C))) := by
  rw [← K.comp1_id1 h, ← K.tensHom_comp1, ← K.comp1_assoc (K.α A' B' C'), K.α_nat1, K.comp1_assoc,
    K.comp1_id1]

theorem αid {A B C C' Z : K.Obj} (h : K.Hom C C') (X : K.Hom Z (K.tensObj (K.tensObj A B) C)) :
    K.comp1 (K.α A B C') (K.comp1 (K.tensHom (K.id1 (K.tensObj A B)) h) X) =
    K.comp1 (K.tensHom (K.id1 A) (K.tensHom (K.id1 B) h)) (K.comp1 (K.α A B C) X) := by
  rw [← K.tensHom_id1, α_nat1_assoc]

theorem αid' {A B C C' : K.Obj} (h : K.Hom C C') :
    K.comp1 (K.α A B C') (K.tensHom (K.id1 (K.tensObj A B)) h) =
    K.comp1 (K.tensHom (K.id1 A) (K.tensHom (K.id1 B) h)) (K.α A B C) := by
  rw [← K.tensHom_id1, K.α_nat1]

theorem αM2 {A B C A' B' C' E F Z : K.Obj} (f : K.Hom A A') (g : K.Hom B B') (h : K.Hom C C')
    (Y : K.Hom E (K.tensObj A B)) (W : K.Hom F C) (X : K.Hom Z (K.tensObj E F)) :
    K.comp1 (K.α A' B' C') (K.comp1 (K.tensHom (K.comp1 (K.tensHom f g) Y) (K.comp1 h W)) X) =
    K.comp1 (K.tensHom f (K.tensHom g h)) (K.comp1 (K.α A B C) (K.comp1 (K.tensHom Y W) X)) := by
  rw [← K.tensHom_comp1, ← K.comp1_assoc (K.α A' B' C'), ← K.comp1_assoc (K.α A' B' C'),
    K.α_nat1, K.comp1_assoc, K.comp1_assoc]

theorem αM3 {A B C A' B' C' F Z : K.Obj} (f : K.Hom A A') (g : K.Hom B B') (h : K.Hom C C')
    (W : K.Hom F C) (X : K.Hom Z (K.tensObj (K.tensObj A B) F)) :
    K.comp1 (K.α A' B' C') (K.comp1 (K.tensHom (K.tensHom f g) (K.comp1 h W)) X) =
    K.comp1 (K.tensHom f (K.tensHom g h)) (K.comp1 (K.α A B C) (K.comp1 (K.tensHom (K.id1 _) W) X)) := by
  rw [← K.comp1_id1 (K.tensHom f g), ← K.tensHom_comp1, ← K.comp1_assoc (K.α A' B' C'),
    ← K.comp1_assoc (K.α A' B' C'), K.α_nat1, K.comp1_assoc, K.comp1_assoc]

theorem vc_hom {A B : K.Obj} {f g h : K.Hom A B} (j : TwoIso K g h) (i : TwoIso K f g) :
    (TwoIso.vc j i).hom = K.vcomp j.hom i.hom := rfl
theorem lw_hom {A B C : K.Obj} (P : K.Hom B C) {f g : K.Hom A B} (i : TwoIso K f g) :
    (TwoIso.lw P i).hom = K.lwhisker P i.hom := rfl
theorem rw_hom {A B C : K.Obj} {f g : K.Hom B C} (i : TwoIso K f g) (Q : K.Hom A B) :
    (TwoIso.rw i Q).hom = K.rwhisker i.hom Q := rfl
theorem tt_hom {A₁ A₂ B₁ B₂ : K.Obj} {f₁ g₁ : K.Hom A₁ B₁} {f₂ g₂ : K.Hom A₂ B₂}
    (i : TwoIso K f₁ g₁) (j : TwoIso K f₂ g₂) : (TwoIso.tt i j).hom = K.tensTwo i.hom j.hom := rfl
theorem idI_hom {A B : K.Obj} (f : K.Hom A B) : (TwoIso.idI f).hom = K.id2 f := rfl
theorem ofEq_hom {A B : K.Obj} {f g : K.Hom A B} (h : f = g) : (TwoIso.ofEq h).hom = eqToTwo h := rfl
theorem reflect_hom {D C X : K.Obj} {ι : K.Hom D C} (ff : FullyFaithfulData K ι) {f g : K.Hom X D}
    (θ : TwoIso K (K.comp1 ι f) (K.comp1 ι g)) : (reflectIso ff θ).hom = ff.reflect θ.hom := rfl
theorem LW_reflect {D C X : K.Obj} {ι : K.Hom D C} (ff : FullyFaithfulData K ι) {f g : K.Hom X D}
    (x : K.TwoHom (K.comp1 ι f) (K.comp1 ι g)) : LW ι (Cell.mk' (ff.reflect x)) = Cell.mk' x := by
  rw [← mk_lwhisker, ff.lwhisker_reflect]

theorem TT_ID_VV {A₁ A₂ B₁ B₂ : K.Obj} (f : K.Hom A₁ B₁) (b a : Cell K A₂ B₂) (h : a.tgt = b.src) :
    TT (ID f) (VV b a) = VV (TT (ID f) b) (TT (ID f) a) := by
  rw [← TT_VV _ _ _ _ rfl h, VV_IDID _ _ rfl]

theorem TT_VV_ID {A₁ A₂ B₁ B₂ : K.Obj} (f : K.Hom A₂ B₂) (b a : Cell K A₁ B₁) (h : a.tgt = b.src) :
    TT (VV b a) (ID f) = VV (TT b (ID f)) (TT a (ID f)) := by
  rw [← TT_VV _ _ _ _ h rfl, VV_IDID _ _ rfl]

theorem VV_assoc' {A B : K.Obj} (c b a : Cell K A B) (h1 : a.tgt = b.src) (h2 : b.tgt = c.src) :
    VV (VV c b) a = VV c (VV b a) := VV_assoc c b a h1 h2

theorem VV_cancel_pair {A B : K.Obj} (x y r : Cell K A B) (h : VV x y = ID y.src) (h1 : r.tgt = y.src)
    (h2 : y.tgt = x.src) : VV x (VV y r) = r := by
  rw [← VV_assoc _ _ _ h1 h2, h, VV_IDl h1.symm]

theorem RW_iso_pair {A B C : K.Obj} {f g : K.Hom B C} (i : TwoIso K f g) (Q Q' : K.Hom A B) (hQ : Q' = Q) :
    VV (RW (Cell.mk' i.hom) Q') (RW (Cell.mk' i.inv) Q) = ID (K.comp1 g Q) := by
  subst hQ; rw [← RW_VV _ _ _ rfl, ← mk_vcomp, i.hom_inv, mk_id2, RW_ID]

theorem LRT_pair {A₁ A₂ B₁ B₂ Z E : K.Obj} (P : K.Hom (K.tensObj B₁ B₂) E) (f : K.Hom A₁ B₁)
    (y y' : Cell K A₂ B₂) (Q Q' : K.Hom Z (K.tensObj A₁ A₂)) (hQ : Q' = Q)
    (h : VV y' y = ID y.src) (h1 : y.tgt = y'.src) :
    VV (LW P (RW (TT (ID f) y') Q')) (LW P (RW (TT (ID f) y) Q)) =
      ID (K.comp1 P (K.comp1 (K.tensHom f y.src) Q)) := by
  subst hQ
  rw [← LW_VV _ _ _ (by simp [h1]), ← RW_VV _ _ _ (by simp [h1]), ← TT_ID_VV _ _ _ h1, h, TT_ID, RW_ID, LW_ID]

theorem L4cell {D C : K.Obj} (c : Cell K (K.tensObj D D) C) (x : K.Hom K.tensUnit D) (f : K.Hom D C) :
    RW (TT (ID f) c) (K.comp1 (K.α D D D) (K.tensHom (K.tensHom (K.id1 D) x) (K.id1 D))) =
      RW (TT (ID f) (RW c (K.tensHom x (K.id1 D)))) (K.α D K.tensUnit D) := by
  rw [K.α_nat1, ← RW_RW, RW_TT, RW_ID, K.comp1_id1]

theorem rwhisker_eqToTwo {A B C : K.Obj} {g₁ g₂ : K.Hom B C} (h : g₁ = g₂) (f : K.Hom A B) :
    K.rwhisker (eqToTwo h) f = eqToTwo (congrArg (fun x => K.comp1 x f) h) := by
  subst h; exact K.rwhisker_id2 _ f

theorem LTT_pair {A₁ A₂ B₁ B₂ E : K.Obj} (P : K.Hom (K.tensObj B₁ B₂) E) (f : K.Hom A₂ B₂)
    (y y' : Cell K A₁ B₁) (h : VV y' y = ID y.src) (h1 : y.tgt = y'.src) :
    VV (LW P (TT y' (ID f))) (LW P (TT y (ID f))) = ID (K.comp1 P (K.tensHom y.src f)) := by
  rw [← LW_VV _ _ _ (by simp [h1]), ← TT_VV_ID _ _ _ h1, h, TT_ID, LW_ID]

theorem L9cell {D C E Z : K.Obj} (c : Cell K (K.tensObj D D) C) (x : K.Hom (K.tensObj D D) D) (f : K.Hom D E)
    (W : K.Hom Z (K.tensObj (K.tensObj D (K.tensObj D D)) D)) :
    RW (TT (ID f) c) (K.comp1 (K.α D D D) (K.comp1 (K.tensHom (K.tensHom (K.id1 D) x) (K.id1 D)) W)) =
      RW (TT (ID f) (RW c (K.tensHom x (K.id1 D)))) (K.comp1 (K.α D (K.tensObj D D) D) W) := by
  rw [← K.comp1_assoc, K.α_nat1, K.comp1_assoc, ← RW_RW, RW_TT, RW_ID, K.comp1_id1]

theorem E15 {X₁ X₂ Y₁ Y₂ Z W V E U : K.Obj} (P : K.Hom (K.tensObj W V) E) (Q : K.Hom (K.tensObj Y₁ Y₂) W)
    (a : Cell K X₁ Y₁) (b : Cell K X₂ Y₂) (γ : K.Hom Z (K.tensObj X₁ X₂)) (f : K.Hom U V) :
    LW P (TT (LW Q (RW (TT a b) γ)) (ID f)) =
      LW (K.comp1 P (K.tensHom Q (K.id1 V))) (RW (TT (TT a b) (ID f)) (K.tensHom γ (K.id1 U))) := by
  conv_rhs => rw [← LW_LW, ← RW_LW, LW_TT, LW_id1, RW_TT, RW_ID, K.comp1_id1, RW_LW]

theorem E5c {A₁ A₂ A₃ B₁ B₂ B₃ Y E Z : K.Obj} (P : K.Hom (K.tensObj B₁ Y) E) (Q : K.Hom (K.tensObj B₂ B₃) Y)
    (a : Cell K A₁ B₁) (b : Cell K A₂ B₂) (c : Cell K A₃ B₃) (δ : K.Hom Z (K.tensObj (K.tensObj A₁ A₂) A₃)) :
    LW (K.comp1 P (K.comp1 (K.tensHom (K.id1 B₁) Q) (K.α B₁ B₂ B₃))) (RW (TT (TT a b) c) δ) =
      LW P (RW (TT a (LW Q (TT b c))) (K.comp1 (K.α A₁ A₂ A₃) δ)) := by
  conv_lhs => rw [← LW_LW, ← LW_LW, ← RW_LW, α_nat_cell, RW_RW, ← RW_LW, LW_TT, LW_id1]

theorem symm'_hom {A B : K.Obj} {f g : K.Hom A B} (i : TwoIso K f g) : (TwoIso.symm' i).hom = i.inv := rfl
theorem symm'_inv {A B : K.Obj} {f g : K.Hom A B} (i : TwoIso K f g) : (TwoIso.symm' i).inv = i.hom := rfl

theorem conj_chain {A B C : K.Obj} (β : Cell K B C) (x x' : Cell K A B) {g₁ g₂ : K.Hom B C}
    {f f' : K.Hom A B} (r : Cell K A C) (h1 : β.src = g₁) (h2 : β.tgt = g₂) (hf : x.src = f)
    (hf' : x.tgt = f') (hx : x.tgt = x'.src) (hinv : VV x' x = ID x.src) (hr : r.tgt = K.comp1 g₁ f) :
    VV (RW β f) r = VV (LW g₂ x') (VV (RW β f') (VV (LW g₁ x) r)) := by
  subst h1 h2 hf hf'
  rw [← xch' β x r rfl rfl rfl rfl hr]
  have ha : (VV (RW β x.src) r).tgt = K.comp1 β.tgt x.src := tgt_VV (b := RW β x.src) hr
  rw [← VV_assoc (LW β.tgt x') (LW β.tgt x) (VV (RW β x.src) r) ha (by simp [hx]),
    ← LW_VV _ _ _ hx, hinv, LW_ID, VV_IDl ha.symm]

theorem V3 {X B E Z : K.Obj} {f g : K.Hom X B} (i : TwoIso K f g) (P : K.Hom (K.tensObj B B) E)
    (Q : K.Hom Z (K.tensObj X X)) (r : Cell K Z E)
    (hr : r.tgt = K.comp1 P (K.comp1 (K.tensHom g g) Q)) :
    VV (LW P (RW (TT (Cell.mk' i.hom) (ID f)) Q)) (VV (LW P (RW (TT (ID f) (Cell.mk' i.inv)) Q))
      (VV (LW P (RW (TT (Cell.mk' i.inv) (ID g)) Q)) r)) =
    VV (LW P (RW (TT (ID g) (Cell.mk' i.inv)) Q)) r := by
  have k1 : VV (TT (ID f) (Cell.mk' i.inv)) (TT (Cell.mk' i.inv) (ID g)) =
      TT (Cell.mk' i.inv) (Cell.mk' i.inv) := by
    rw [← TT_VV (ID f) (Cell.mk' i.inv) (Cell.mk' i.inv) (ID g) rfl rfl,
      VV_IDl (a := Cell.mk' i.inv) rfl, VV_IDr (b := Cell.mk' i.inv) rfl]
  have k2 : VV (TT (Cell.mk' i.hom) (ID f)) (TT (Cell.mk' i.inv) (Cell.mk' i.inv)) =
      TT (ID g) (Cell.mk' i.inv) := by
    rw [← TT_VV (Cell.mk' i.hom) (Cell.mk' i.inv) (ID f) (Cell.mk' i.inv) rfl rfl, ← mk_vcomp, i.hom_inv,
      mk_id2, VV_IDl (a := Cell.mk' i.inv) rfl]
  have j1 : VV (LW P (RW (TT (ID f) (Cell.mk' i.inv)) Q)) (LW P (RW (TT (Cell.mk' i.inv) (ID g)) Q)) =
      LW P (RW (TT (Cell.mk' i.inv) (Cell.mk' i.inv)) Q) := by
    rw [← LW_VV _ _ _ rfl, ← RW_VV _ _ _ rfl, k1]
  have j2 : VV (LW P (RW (TT (Cell.mk' i.hom) (ID f)) Q)) (LW P (RW (TT (Cell.mk' i.inv) (Cell.mk' i.inv)) Q)) =
      LW P (RW (TT (ID g) (Cell.mk' i.inv)) Q) := by
    rw [← LW_VV _ _ _ rfl, ← RW_VV _ _ _ rfl, k2]
  rw [VV_cancel j1 hr rfl, VV_cancel j2 hr rfl]

theorem RWTTi {A₁ A₂ B₁ B₂ C₂ Z : K.Obj} (f : K.Hom A₁ B₁) (c : Cell K B₂ C₂) (g : K.Hom A₂ B₂)
    (Q : K.Hom Z (K.tensObj A₁ A₂)) :
    RW (TT (ID f) (RW c g)) Q = RW (TT (ID (K.id1 B₁)) c) (K.comp1 (K.tensHom f g) Q) := by
  rw [← RW_RW, RW_TT, RW_ID, K.id1_comp1]

theorem RWTTi' {A₁ A₂ B₁ B₂ C₂ Z : K.Obj} (f : K.Hom A₁ B₁) (c : Cell K B₂ C₂) (g : K.Hom A₂ B₂)
    (Q : K.Hom Z (K.tensObj A₁ A₂)) :
    RW (TT (ID f) (RW c g)) Q = RW (TT (ID f) c) (K.comp1 (K.tensHom (K.id1 A₁) g) Q) := by
  rw [← RW_RW, RW_TT, RW_ID, K.comp1_id1]

theorem conjG {X : K.Obj} (z : Cell K X (K.tensObj D D)) :
    LW ι (LW mD z) = VV (RW (Cell.mk' pm.inv) z.tgt)
      (VV (LW algC.m (LW (K.tensHom ι ι) z)) (RW (Cell.mk' pm.hom) z.src)) := by
  have h := interchange_cell (Cell.mk' pm.hom) z
  rw [LW_LW, LW_LW]
  erw [h]
  rw [← VV_assoc _ _ _ rfl rfl, ← RW_VV _ _ _ rfl, ← mk_vcomp, pm.inv_hom, mk_id2, RW_ID]
  exact (VV_IDl rfl).symm

noncomputable def θA : TwoIso K (K.comp1 ι (K.comp1 mD (K.tensHom mD (K.id1 D))))
    (K.comp1 ι (K.comp1 mD (K.comp1 (K.tensHom (K.id1 D) mD) (K.α D D D)))) :=
  TwoIso.vc (TwoIso.ofEq (K.comp1_assoc ι mD (K.comp1 (K.tensHom (K.id1 D) mD) (K.α D D D))))
  (TwoIso.vc (TwoIso.rw (TwoIso.symm' pm) (K.comp1 (K.tensHom (K.id1 D) mD) (K.α D D D)))
    (TwoIso.vc
      (TwoIso.ofEq (by
          rw [K.comp1_assoc algC.m, ← K.comp1_assoc (K.tensHom ι ι) (K.tensHom (K.id1 D) mD)]
          rw [K.tensHom_comp1, K.comp1_id1]))
      (TwoIso.vc
        (TwoIso.lw algC.m
          (TwoIso.rw (TwoIso.tt (TwoIso.idI ι) (TwoIso.symm' pm)) (K.α D D D)))
        (TwoIso.vc
          (TwoIso.ofEq (by
          rw [K.comp1_assoc algC.m, K.comp1_assoc (K.tensHom (K.id1 C) algC.m)]
          rw [K.α_nat1 ι ι ι]
          rw [← K.comp1_assoc (K.tensHom (K.id1 C) algC.m) (K.tensHom ι (K.tensHom ι ι))]
          rw [K.tensHom_comp1, K.id1_comp1]))
          (TwoIso.vc
            (TwoIso.rw algC.assoc (K.tensHom (K.tensHom ι ι) ι))
            (TwoIso.vc
              (TwoIso.ofEq (by
          rw [K.comp1_assoc, K.tensHom_comp1, K.id1_comp1]))
              (TwoIso.vc
                (TwoIso.lw algC.m (TwoIso.tt pm (TwoIso.idI ι)))
                (TwoIso.vc
                  (TwoIso.ofEq (by
          rw [K.tensHom_comp1, K.comp1_id1]))
                  (TwoIso.vc
                    (TwoIso.ofEq (K.comp1_assoc algC.m (K.tensHom ι ι) (K.tensHom mD (K.id1 D))))
                    (TwoIso.vc
                      (TwoIso.rw pm (K.tensHom mD (K.id1 D)))
                      (TwoIso.ofEq (K.comp1_assoc ι mD (K.tensHom mD (K.id1 D))).symm)))))))))))

noncomputable def θL : TwoIso K (K.comp1 ι (K.comp1 mD (K.tensHom uD (K.id1 D)))) (K.comp1 ι (K.lu D)) :=
  TwoIso.vc (TwoIso.ofEq (K.lu_nat1 ι))
    (TwoIso.vc
      (TwoIso.rw algC.unitL (K.tensHom (K.id1 K.tensUnit) ι))
      (TwoIso.vc
        (TwoIso.ofEq (by
          rw [K.comp1_assoc, K.tensHom_comp1, K.comp1_id1, K.id1_comp1]))
        (TwoIso.vc
          (TwoIso.lw algC.m (TwoIso.tt pu (TwoIso.idI ι)))
          (TwoIso.vc
            (TwoIso.ofEq (by
          rw [K.tensHom_comp1, K.comp1_id1]))
            (TwoIso.vc
              (TwoIso.ofEq (K.comp1_assoc algC.m (K.tensHom ι ι) (K.tensHom uD (K.id1 D))))
              (TwoIso.vc
                (TwoIso.rw pm (K.tensHom uD (K.id1 D)))
                (TwoIso.ofEq (K.comp1_assoc ι mD (K.tensHom uD (K.id1 D))).symm)))))))

noncomputable def θR : TwoIso K (K.comp1 ι (K.comp1 mD (K.tensHom (K.id1 D) uD))) (K.comp1 ι (K.ρ D)) :=
  TwoIso.vc (TwoIso.ofEq (K.ρ_nat1 ι))
    (TwoIso.vc
      (TwoIso.rw algC.unitR (K.tensHom ι (K.id1 K.tensUnit)))
      (TwoIso.vc
        (TwoIso.ofEq (by
          rw [K.comp1_assoc, K.tensHom_comp1, K.id1_comp1, K.comp1_id1]))
        (TwoIso.vc
          (TwoIso.lw algC.m (TwoIso.tt (TwoIso.idI ι) pu))
          (TwoIso.vc
            (TwoIso.ofEq (by
          rw [K.tensHom_comp1, K.comp1_id1]))
            (TwoIso.vc
              (TwoIso.ofEq (K.comp1_assoc algC.m (K.tensHom ι ι) (K.tensHom (K.id1 D) uD)))
              (TwoIso.vc
                (TwoIso.rw pm (K.tensHom (K.id1 D) uD))
                (TwoIso.ofEq (K.comp1_assoc ι mD (K.tensHom (K.id1 D) uD)).symm)))))))

set_option maxHeartbeats 4000000 in
noncomputable def algDD : PseudoAlgebra K D where
  m := mD
  u := uD
  assoc := reflectIso ff (θA algC pm)
  unitL := reflectIso ff (θL algC pm pu)
  unitR := reflectIso ff (θR algC pm pu)
  pentagon := by
    apply ff_inj ff
    apply mk_inj
    simp only [K.lwhisker_vcomp, lwhisker_eqToTwo]
    repeat (first | rw [mk_vcomp] | rw [mk_eqToTwo] | rw [mk_lwhisker] | rw [mk_rwhisker] | rw [mk_tensTwo] | rw [mk_id2])
    rw [RW_LW mD]
    rw [conjG algC pm, conjG algC pm]
    simp only [← RW_LW]
    simp only [LW_TT, reflect_hom, LW_reflect, LW_ID]
    simp only [θA, vc_hom, lw_hom, rw_hom, tt_hom, idI_hom, ofEq_hom, symm'_hom]
    repeat (first | rw [mk_vcomp] | rw [mk_eqToTwo] | rw [mk_lwhisker] | rw [mk_rwhisker] | rw [mk_tensTwo] | rw [mk_id2])
    simp only [src_RW, tgt_RW, src_TT, tgt_TT, src_mk, tgt_mk, src_ID, tgt_ID, src_LW, tgt_LW]
    simp (disch := (first | rfl | (simp (maxDischargeDepth := 20) only [src_mk, tgt_mk, src_ID, tgt_ID, src_LW, tgt_LW, src_RW, tgt_RW, src_TT, tgt_TT, src_VV, tgt_VV, K.comp1_assoc, K.comp1_id1, K.id1_comp1, tensHom_comp1_assoc, K.tensHom_comp1, K.tensHom_id1]; done) | (simp (maxDischargeDepth := 20) [K.comp1_assoc, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, K.tensHom_id1, α_nat1_assoc, K.α_nat1, αM1, αM1', αM2, αM3, αid, αid']; done))) only [RW_VV, LW_VV, TT_ID_VV, TT_VV_ID, RW_RW, LW_LW, RW_LW, VV_assoc', RW_ID, LW_ID, TT_ID,
      VV_IDl, VV_IDr, TT_ID_LW, TT_LW_ID, RW_id1, LW_id1, K.comp1_assoc, K.comp1_id1, K.id1_comp1]
    rw [VV_cancel_pair _ _ _ (RW_iso_pair pm _ _ ?p1a) ?p1b ?p1c]
    rw [VV_cancel_pair _ _ _ (RW_iso_pair pm _ _ ?p2a) ?p2b ?p2c]
    rw [VV_cancel_pair _ _ _ (RW_iso_pair pm _ _ ?p3a) ?p3b ?p3c]
    rw [show RW (TT (Cell.mk' pm.hom) (ID ι)) (K.comp1 (K.tensHom (K.tensHom (K.id1 D) mD) (K.id1 D))
        (K.tensHom (K.α D D D) (K.id1 D))) = TT (RW (Cell.mk' pm.hom) (K.comp1 (K.tensHom (K.id1 D) mD) (K.α D D D)))
        (ID ι) by rw [K.tensHom_comp1, K.comp1_id1, RW_TT, RW_ID, K.comp1_id1]]
    rw [VV_cancel_pair _ _ _ (LTT_pair algC.m ι (RW (Cell.mk' pm.inv) (K.comp1 (K.tensHom (K.id1 D) mD) (K.α D D D)))
      (RW (Cell.mk' pm.hom) (K.comp1 (K.tensHom (K.id1 D) mD) (K.α D D D)))
      (by rw [← RW_VV _ _ _ rfl, ← mk_vcomp, pm.hom_inv, mk_id2, RW_ID]) rfl) ?p4b ?p4c]
    rw [L9cell]
    rw [VV_cancel_pair _ _ _ (LRT_pair algC.m ι (RW (Cell.mk' pm.inv) (K.tensHom mD (K.id1 D)))
      (RW (Cell.mk' pm.hom) (K.tensHom mD (K.id1 D))) _ _ rfl
      (by rw [← RW_VV _ _ _ rfl, ← mk_vcomp, pm.hom_inv, mk_id2, RW_ID]) rfl) ?p5b ?p5c]
    rw [E15 algC.m algC.m (ID ι) (Cell.mk' pm.inv) (K.α D D D) ι]
    rw [← xch' (Cell.mk' algC.assoc.hom) (RW (TT (TT (ID ι) (Cell.mk' pm.inv)) (ID ι)) (K.tensHom (K.α D D D) (K.id1 D)))
      _ rfl rfl rfl ?p6a ?p6b]
    rw [E5c]
    rw [VV_cancel_pair _ _ _ (LRT_pair algC.m ι (LW algC.m (TT (Cell.mk' pm.inv) (ID ι)))
      (LW algC.m (TT (Cell.mk' pm.hom) (ID ι))) _ _ ?p7a
      (by rw [← LW_VV _ _ _ rfl, ← TT_VV_ID _ _ _ rfl, ← mk_vcomp, pm.hom_inv, mk_id2, TT_ID, LW_ID]) rfl) ?p7b ?p7c]
    have hP0 : VV (RW (LW algC.m (TT (ID (K.id1 C)) (Cell.mk' algC.assoc.hom)))
          (K.comp1 (K.α C (K.tensObj C C) C) (K.tensHom (K.α C C C) (K.id1 C))))
        (VV (RW (Cell.mk' algC.assoc.hom)
            (K.comp1 (K.tensHom (K.tensHom (K.id1 C) algC.m) (K.id1 C)) (K.tensHom (K.α C C C) (K.id1 C))))
          (LW algC.m (TT (Cell.mk' algC.assoc.hom) (ID (K.id1 C))))) =
        VV (RW (Cell.mk' algC.assoc.hom)
            (K.comp1 (K.tensHom (K.tensHom (K.id1 C) (K.id1 C)) algC.m) (K.α (K.tensObj C C) C C)))
          (RW (Cell.mk' algC.assoc.hom) (K.tensHom (K.tensHom algC.m (K.id1 C)) (K.id1 C))) := by
      have h := congrArg (fun z => Cell.mk' z) algC.pentagon
      repeat (first | rw [mk_vcomp] at h | rw [mk_eqToTwo] at h | rw [mk_lwhisker] at h | rw [mk_rwhisker] at h | rw [mk_tensTwo] at h | rw [mk_id2] at h)
      simp (disch := (first | rfl | (simp (maxDischargeDepth := 20) only [src_mk, tgt_mk, src_ID, tgt_ID, src_LW, tgt_LW, src_RW, tgt_RW, src_TT, tgt_TT, src_VV, tgt_VV, K.comp1_assoc, K.comp1_id1, K.id1_comp1, tensHom_comp1_assoc, K.tensHom_comp1, K.tensHom_id1]; done) | (simp (maxDischargeDepth := 20) [K.comp1_assoc, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, K.tensHom_id1, α_nat1_assoc, K.α_nat1, αM1, αM1', αM2, αM3, αid, αid']; done))) only [VV_IDl, VV_IDr, VV_assoc'] at h
      exact h
    have e16 : LW algC.m (TT (RW (Cell.mk' algC.assoc.hom) (K.tensHom (K.tensHom ι ι) ι)) (ID ι)) =
        RW (LW algC.m (TT (Cell.mk' algC.assoc.hom) (ID (K.id1 C)))) (K.tensHom (K.tensHom (K.tensHom ι ι) ι) ι) := by
      rw [RW_LW, RW_TT, RW_ID, K.id1_comp1]
    have e15 : RW (Cell.mk' algC.assoc.hom)
          (RW (TT (TT (ID ι) (Cell.mk' pm.inv)) (ID ι)) (K.tensHom (K.α D D D) (K.id1 D))).src =
        RW (RW (Cell.mk' algC.assoc.hom)
            (K.comp1 (K.tensHom (K.tensHom (K.id1 C) algC.m) (K.id1 C)) (K.tensHom (K.α C C C) (K.id1 C))))
          (K.tensHom (K.tensHom (K.tensHom ι ι) ι) ι) := by
      rw [RW_RW]
      exact congrArg (RW (Cell.mk' algC.assoc.hom)) (by (first | rfl | (simp (maxDischargeDepth := 20) only [src_mk, tgt_mk, src_ID, tgt_ID, src_LW, tgt_LW, src_RW, tgt_RW, src_TT, tgt_TT, src_VV, tgt_VV, K.comp1_assoc, K.comp1_id1, K.id1_comp1, tensHom_comp1_assoc, K.tensHom_comp1, K.tensHom_id1]; done) | (simp (maxDischargeDepth := 20) [K.comp1_assoc, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, K.tensHom_id1, α_nat1_assoc, K.α_nat1, αM1, αM1', αM2, αM3, αid, αid']; done)))
    have e4 : LW algC.m (RW (TT (ID ι) (RW (Cell.mk' algC.assoc.hom) (K.tensHom (K.tensHom ι ι) ι)))
          (K.comp1 (K.α D (K.tensObj D D) D) (K.tensHom (K.α D D D) (K.id1 D)))) =
        RW (RW (LW algC.m (TT (ID (K.id1 C)) (Cell.mk' algC.assoc.hom)))
          (K.comp1 (K.α C (K.tensObj C C) C) (K.tensHom (K.α C C C) (K.id1 C))))
          (K.tensHom (K.tensHom (K.tensHom ι ι) ι) ι) := by
      rw [RW_RW, RW_LW, RWTTi]
      exact congrArg (fun q => LW algC.m (RW (TT (ID (K.id1 C)) (Cell.mk' algC.assoc.hom)) q)) (by (first | rfl | (simp (maxDischargeDepth := 20) only [src_mk, tgt_mk, src_ID, tgt_ID, src_LW, tgt_LW, src_RW, tgt_RW, src_TT, tgt_TT, src_VV, tgt_VV, K.comp1_assoc, K.comp1_id1, K.id1_comp1, tensHom_comp1_assoc, K.tensHom_comp1, K.tensHom_id1]; done) | (simp (maxDischargeDepth := 20) [K.comp1_assoc, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, K.tensHom_id1, α_nat1_assoc, K.α_nat1, αM1, αM1', αM2, αM3, αid, αid']; done)))
    rw [e4, e15, e16]
    rw [VV_cancel (RW_VV (RW (Cell.mk' algC.assoc.hom)
            (K.comp1 (K.tensHom (K.tensHom (K.id1 C) algC.m) (K.id1 C)) (K.tensHom (K.α C C C) (K.id1 C))))
          (LW algC.m (TT (Cell.mk' algC.assoc.hom) (ID (K.id1 C)))) (K.tensHom (K.tensHom (K.tensHom ι ι) ι) ι) ?l1).symm ?l2 ?l3]
    rw [VV_cancel (RW_VV (RW (LW algC.m (TT (ID (K.id1 C)) (Cell.mk' algC.assoc.hom)))
          (K.comp1 (K.α C (K.tensObj C C) C) (K.tensHom (K.α C C C) (K.id1 C))))
        (VV (RW (Cell.mk' algC.assoc.hom)
            (K.comp1 (K.tensHom (K.tensHom (K.id1 C) algC.m) (K.id1 C)) (K.tensHom (K.α C C C) (K.id1 C))))
          (LW algC.m (TT (Cell.mk' algC.assoc.hom) (ID (K.id1 C))))) (K.tensHom (K.tensHom (K.tensHom ι ι) ι) ι) ?l4).symm ?l5 ?l6]
    rw [hP0, RW_VV _ _ _ ?l7, RW_RW, RW_RW]
    rw [VV_assoc _ _ _ ?l8 ?l9]
    -- RHS
    rw [conj_chain (Cell.mk' algC.assoc.hom) (TT (TT (Cell.mk' pm.hom) (ID ι)) (ID ι))
      (TT (TT (Cell.mk' pm.inv) (ID ι)) (ID ι)) (g₁ := K.comp1 algC.m (K.tensHom algC.m (K.id1 C)))
      (g₂ := K.comp1 algC.m (K.comp1 (K.tensHom (K.id1 C) algC.m) (K.α C C C)))
      (f := K.comp1 (K.tensHom (K.tensHom ι ι) ι) (K.tensHom (K.tensHom mD (K.id1 D)) (K.id1 D)))
      (f' := K.tensHom (K.tensHom (K.comp1 algC.m (K.tensHom ι ι)) ι) ι) _ rfl rfl ?c1 rfl rfl
      (by rw [← TT_VV_ID _ _ _ rfl, ← TT_VV_ID _ _ _ rfl, ← mk_vcomp, pm.inv_hom, mk_id2, TT_ID, TT_ID]) ?c3]
    have eR4 : LW algC.m (RW (TT (Cell.mk' pm.hom) (ID ι))
          (K.comp1 (K.tensHom (K.tensHom (K.id1 D) (K.id1 D)) mD) (K.α (K.tensObj D D) D D))) =
        LW algC.m (RW (TT (Cell.mk' pm.hom) (ID (K.comp1 ι mD))) (K.α (K.tensObj D D) D D)) := by
      conv_lhs => rw [← RW_RW, RW_TT, K.tensHom_id1, RW_id1, RW_ID]
    have eR7 : LW algC.m (RW (TT (ID ι) (Cell.mk' pm.inv)) (K.comp1 (K.α D D D) (K.tensHom (K.tensHom mD (K.id1 D)) (K.id1 D)))) =
        LW algC.m (RW (TT (ID (K.comp1 ι mD)) (Cell.mk' pm.inv)) (K.α (K.tensObj D D) D D)) := by
      conv_lhs => rw [K.α_nat1, ← RW_RW, RW_TT, RW_ID, K.tensHom_id1, RW_id1]
    have eRx : LW (K.comp1 algC.m (K.comp1 (K.tensHom (K.id1 C) algC.m) (K.α C C C)))
          (TT (TT (Cell.mk' pm.inv) (ID ι)) (ID ι)) =
        LW algC.m (RW (TT (Cell.mk' pm.inv) (ID (K.comp1 algC.m (K.tensHom ι ι)))) (K.α (K.tensObj D D) D D)) := by
      conv_lhs => rw [← LW_LW, ← LW_LW, α_nat_cell, ← RW_LW, LW_TT, LW_id1, TT_ID, LW_ID]
    rw [eR4, eR7, eRx, V3 pm algC.m (K.α (K.tensObj D D) D D) _ ?v1]
    have eV : LW algC.m (RW (TT (ID (K.comp1 algC.m (K.tensHom ι ι))) (Cell.mk' pm.inv)) (K.α (K.tensObj D D) D D)) =
        LW (K.comp1 algC.m (K.tensHom algC.m (K.id1 C))) (RW (TT (TT (ID ι) (ID ι)) (Cell.mk' pm.inv)) (K.α (K.tensObj D D) D D)) := by
      conv_rhs => rw [← LW_LW, ← RW_LW, LW_TT, LW_id1, TT_ID, LW_ID]
    rw [eV]
    rw [← xch' (Cell.mk' algC.assoc.hom) (RW (TT (TT (ID ι) (ID ι)) (Cell.mk' pm.inv)) (K.α (K.tensObj D D) D D))
      (g₁ := K.comp1 algC.m (K.tensHom algC.m (K.id1 C)))
      (g₂ := K.comp1 algC.m (K.comp1 (K.tensHom (K.id1 C) algC.m) (K.α C C C)))
      (f₁ := K.comp1 (K.tensHom (K.tensHom ι ι) (K.comp1 algC.m (K.tensHom ι ι))) (K.α (K.tensObj D D) D D))
      (f₂ := K.comp1 (K.tensHom (K.tensHom ι ι) ι) (K.comp1 (K.tensHom (K.tensHom (K.id1 D) (K.id1 D)) mD) (K.α (K.tensObj D D) D D)))
      _ rfl rfl rfl ?x4 ?x5]
    refine congrArg₂ VV ?q1 (congrArg₂ VV ?q2 (congrArg₂ VV ?q3 (congrArg₂ VV ?q4
      (congrArg₂ VV ?q5 (congrArg₂ VV ?q6 (congrArg₂ VV ?q7 ?q8))))))
    · apply congrArg (RW (Cell.mk' pm.inv))
      rw [show K.tensHom (K.id1 D) (K.comp1 mD (K.comp1 (K.tensHom (K.id1 D) mD) (K.α D D D))) =
        K.comp1 (K.tensHom (K.id1 D) mD) (K.comp1 (K.tensHom (K.id1 D) (K.tensHom (K.id1 D) mD))
          (K.tensHom (K.id1 D) (K.α D D D))) by simp only [K.tensHom_comp1, K.id1_comp1]]
      simp only [K.comp1_assoc]
      rw [K.pentagon1, α_nat1_assoc]
    · rw [RWTTi']
      apply congrArg (fun q => LW algC.m (RW (TT (ID ι) (Cell.mk' pm.inv)) q))
      rw [show K.tensHom (K.id1 D) (K.comp1 (K.tensHom (K.id1 D) mD) (K.α D D D)) =
        K.comp1 (K.tensHom (K.id1 D) (K.tensHom (K.id1 D) mD)) (K.tensHom (K.id1 D) (K.α D D D)) by
          simp only [K.tensHom_comp1, K.id1_comp1]]
      simp only [K.comp1_assoc]
      rw [K.pentagon1, α_nat1_assoc]
    · conv_lhs => rw [← RW_LW algC.m (TT (ID ι) (Cell.mk' pm.inv)) (K.α D D D), RWTTi']
      conv_rhs => rw [← LW_LW, ← LW_LW, ← RW_LW, α_nat_cell, RW_RW, ← RW_LW, LW_TT, LW_id1]
      rw [K.pentagon1]
    · apply congrArg (RW (Cell.mk' algC.assoc.hom))
      (first | rfl | (simp (maxDischargeDepth := 20) only [src_mk, tgt_mk, src_ID, tgt_ID, src_LW, tgt_LW, src_RW, tgt_RW, src_TT, tgt_TT, src_VV, tgt_VV, K.comp1_assoc, K.comp1_id1, K.id1_comp1, tensHom_comp1_assoc, K.tensHom_comp1, K.tensHom_id1]; done) | (simp (maxDischargeDepth := 20) [K.comp1_assoc, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, K.tensHom_id1, α_nat1_assoc, K.α_nat1, αM1, αM1', αM2, αM3, αid, αid']; done))
    · apply congrArg (RW (Cell.mk' algC.assoc.hom))
      simp only [K.tensHom_comp1, K.id1_comp1, K.comp1_id1]
    · conv_rhs => rw [← LW_LW, LW_TT, LW_id1]
    · conv_rhs => rw [RW_TT, RW_ID, K.comp1_id1]
    · apply congrArg (RW (Cell.mk' pm.hom))
      simp only [K.tensHom_comp1, K.id1_comp1, K.comp1_id1]
    all_goals (try (first | rfl | (simp (maxDischargeDepth := 20) only [src_mk, tgt_mk, src_ID, tgt_ID, src_LW, tgt_LW, src_RW, tgt_RW, src_TT, tgt_TT, src_VV, tgt_VV, K.comp1_assoc, K.comp1_id1, K.id1_comp1, tensHom_comp1_assoc, K.tensHom_comp1, K.tensHom_id1]; done) | (simp (maxDischargeDepth := 20) [K.comp1_assoc, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, K.tensHom_id1, α_nat1_assoc, K.α_nat1, αM1, αM1', αM2, αM3, αid, αid']; done)))
  triangle := by
    apply ff_inj ff
    apply mk_inj
    simp only [K.lwhisker_vcomp, lwhisker_eqToTwo]
    repeat (first | rw [mk_vcomp] | rw [mk_eqToTwo] | rw [mk_lwhisker] | rw [mk_rwhisker] | rw [mk_tensTwo] | rw [mk_id2])
    rw [conjG algC pm, conjG algC pm]
    rw [← RW_LW ι, ← RW_LW (K.tensHom ι ι)]
    rw [LW_TT, LW_TT]
    simp only [reflect_hom, LW_reflect, LW_ID]
    simp only [θA, θL, θR, vc_hom, lw_hom, rw_hom, tt_hom, idI_hom, ofEq_hom, symm'_hom]
    repeat (first | rw [mk_vcomp] | rw [mk_eqToTwo] | rw [mk_lwhisker] | rw [mk_rwhisker] | rw [mk_tensTwo] | rw [mk_id2])
    simp only [src_RW, tgt_RW, src_TT, tgt_TT, src_mk, tgt_mk, src_ID, tgt_ID, src_LW, tgt_LW]
    simp (disch := (first | rfl | (simp (maxDischargeDepth := 20) only [src_mk, tgt_mk, src_ID, tgt_ID, src_LW, tgt_LW, src_RW, tgt_RW, src_TT, tgt_TT, src_VV, tgt_VV, K.comp1_assoc, K.comp1_id1, K.id1_comp1, tensHom_comp1_assoc, K.tensHom_comp1, K.tensHom_id1]; done) | (simp (maxDischargeDepth := 20) [caL, caR, caU, caV, CA.comp, CA.tens, CA.ofAdj, αi, lui, ρi, CA.iso, CA.idA, K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, comp1_cancel (K.luInv_lu _), comp1_cancel (K.lu_luInv _), K.luInv_lu, K.lu_luInv, comp1_cancel (K.ρInv_ρ _), comp1_cancel (K.ρ_ρInv _), K.ρInv_ρ, K.ρ_ρInv, K.tensHom_id1, αInv_nat1_assoc, lu_nat1_assoc, K.lu_nat1, ρ_nat1_assoc, K.ρ_nat1]; done) | (simp (maxDischargeDepth := 20) [caL, caR, caU, caV, CA.comp, CA.tens, CA.ofAdj, αi, lui, ρi, CA.iso, CA.idA, K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, comp1_cancel (K.luInv_lu _), comp1_cancel (K.lu_luInv _), K.luInv_lu, K.lu_luInv, comp1_cancel (K.ρInv_ρ _), comp1_cancel (K.ρ_ρInv _), K.ρInv_ρ, K.ρ_ρInv, ← K.tensHom_id1, tensHom_idid_comp, comp_tensHom_idid, α_push, α_push0, αInv_push, αInv_push0, lu_nat1_assoc, K.lu_nat1, ρ_nat1_assoc, K.ρ_nat1]; done) | (simp (maxDischargeDepth := 20) [caL, caR, caU, caV, CA.comp, CA.tens, CA.ofAdj, αi, lui, ρi, CA.iso, CA.idA, K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, comp1_cancel (K.luInv_lu _), comp1_cancel (K.lu_luInv _), K.luInv_lu, K.lu_luInv, comp1_cancel (K.ρInv_ρ _), comp1_cancel (K.ρ_ρInv _), K.ρInv_ρ, K.ρ_ρInv, K.tensHom_id1, αInv_nat1_assoc, α_nat1_assoc, K.α_nat1, αInv_nat1, lu_nat1_assoc, K.lu_nat1, ρ_nat1_assoc, K.ρ_nat1]; done))) only [RW_VV, LW_VV, TT_ID_VV, TT_VV_ID, RW_RW, LW_LW, RW_LW, VV_assoc', RW_ID, LW_ID, TT_ID,
      VV_IDl, VV_IDr, TT_ID_LW, TT_LW_ID, RW_id1, LW_id1, K.comp1_assoc, K.comp1_id1, K.id1_comp1]
    rw [VV_cancel_pair _ _ _ (RW_iso_pair pm _ _ ?m1a) ?m1b ?m1c]
    rw [L4cell]
    rw [VV_cancel_pair _ _ _ (LRT_pair algC.m ι (RW (Cell.mk' pm.inv) (K.tensHom uD (K.id1 D)))
      (RW (Cell.mk' pm.hom) (K.tensHom uD (K.id1 D))) _ _ rfl
      (by rw [← RW_VV _ _ _ rfl, ← mk_vcomp, pm.hom_inv, mk_id2, RW_ID]) rfl) ?m2b ?m2c]
    have E8 : LW algC.m (RW (TT (ID ι) (LW algC.m (TT (Cell.mk' pu.hom) (ID ι)))) (K.α D K.tensUnit D)) =
        LW (K.comp1 algC.m (K.comp1 (K.tensHom (K.id1 C) algC.m) (K.α C C C)))
          (TT (TT (ID ι) (Cell.mk' pu.hom)) (ID ι)) := by
      symm
      rw [← LW_LW, ← LW_LW, α_nat_cell, ← RW_LW, LW_TT, LW_id1]
    rw [E8, xch' (Cell.mk' algC.assoc.hom) (TT (TT (ID ι) (Cell.mk' pu.hom)) (ID ι)) _ rfl rfl ?m3a rfl ?m3b]
    have hT := congrArg (fun z => Cell.mk' (K.rwhisker z (K.tensHom (K.tensHom ι (K.id1 K.tensUnit)) ι))) algC.triangle
    simp only [K.rwhisker_vcomp, rwhisker_eqToTwo] at hT
    repeat (first | rw [mk_vcomp] at hT | rw [mk_eqToTwo] at hT | rw [mk_lwhisker] at hT | rw [mk_rwhisker] at hT | rw [mk_tensTwo] at hT | rw [mk_id2] at hT)
    simp (disch := (first | rfl | (simp (maxDischargeDepth := 20) only [src_mk, tgt_mk, src_ID, tgt_ID, src_LW, tgt_LW, src_RW, tgt_RW, src_TT, tgt_TT, src_VV, tgt_VV, K.comp1_assoc, K.comp1_id1, K.id1_comp1, tensHom_comp1_assoc, K.tensHom_comp1, K.tensHom_id1]; done) | (simp (maxDischargeDepth := 20) [caL, caR, caU, caV, CA.comp, CA.tens, CA.ofAdj, αi, lui, ρi, CA.iso, CA.idA, K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, comp1_cancel (K.luInv_lu _), comp1_cancel (K.lu_luInv _), K.luInv_lu, K.lu_luInv, comp1_cancel (K.ρInv_ρ _), comp1_cancel (K.ρ_ρInv _), K.ρInv_ρ, K.ρ_ρInv, K.tensHom_id1, αInv_nat1_assoc, lu_nat1_assoc, K.lu_nat1, ρ_nat1_assoc, K.ρ_nat1]; done) | (simp (maxDischargeDepth := 20) [caL, caR, caU, caV, CA.comp, CA.tens, CA.ofAdj, αi, lui, ρi, CA.iso, CA.idA, K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, comp1_cancel (K.luInv_lu _), comp1_cancel (K.lu_luInv _), K.luInv_lu, K.lu_luInv, comp1_cancel (K.ρInv_ρ _), comp1_cancel (K.ρ_ρInv _), K.ρInv_ρ, K.ρ_ρInv, ← K.tensHom_id1, tensHom_idid_comp, comp_tensHom_idid, α_push, α_push0, αInv_push, αInv_push0, lu_nat1_assoc, K.lu_nat1, ρ_nat1_assoc, K.ρ_nat1]; done) | (simp (maxDischargeDepth := 20) [caL, caR, caU, caV, CA.comp, CA.tens, CA.ofAdj, αi, lui, ρi, CA.iso, CA.idA, K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, comp1_cancel (K.luInv_lu _), comp1_cancel (K.lu_luInv _), K.luInv_lu, K.lu_luInv, comp1_cancel (K.ρInv_ρ _), comp1_cancel (K.ρ_ρInv _), K.ρInv_ρ, K.ρ_ρInv, K.tensHom_id1, αInv_nat1_assoc, α_nat1_assoc, K.α_nat1, αInv_nat1, lu_nat1_assoc, K.lu_nat1, ρ_nat1_assoc, K.ρ_nat1]; done))) only [RW_VV, LW_VV, TT_ID_VV, TT_VV_ID, RW_RW, LW_LW, RW_LW, VV_assoc', RW_ID, LW_ID, TT_ID,
      VV_IDl, VV_IDr, TT_ID_LW, TT_LW_ID, RW_id1, LW_id1, K.comp1_assoc, K.comp1_id1, K.id1_comp1] at hT
    rw [K.α_nat1, ← RW_RW, RW_TT, RW_ID, K.id1_comp1, RW_TT, RW_ID, K.id1_comp1] at hT
    simp only [K.tensHom_comp1, K.id1_comp1, K.comp1_id1] at hT
    simp only [tgt_TT, tgt_mk, tgt_ID, src_mk, src_TT, src_ID]
    rw [VV_cancel hT ?m4a ?m4b]
    have e10 : RW (Cell.mk' pm.inv) (K.comp1 (K.tensHom (K.id1 D) (K.lu D)) (K.α D K.tensUnit D)) =
        RW (Cell.mk' pm.inv) (K.tensHom (K.ρ D) (K.id1 D)) := by rw [K.triangle1]
    have e3 : LW (K.comp1 algC.m (K.tensHom algC.m (K.id1 C))) (TT (TT (ID ι) (Cell.mk' pu.hom)) (ID ι)) =
        LW algC.m (TT (LW algC.m (TT (ID ι) (Cell.mk' pu.hom))) (ID ι)) := by
      rw [← LW_LW, LW_TT, LW_id1]
    have e2 : LW algC.m (RW (TT (Cell.mk' pm.hom) (ID ι)) (K.tensHom (K.tensHom (K.id1 D) uD) (K.id1 D))) =
        LW algC.m (TT (RW (Cell.mk' pm.hom) (K.tensHom (K.id1 D) uD)) (ID ι)) := by
      rw [RW_TT, RW_ID, K.comp1_id1]
    have e1 : RW (Cell.mk' pm.hom) (K.comp1 (K.tensHom mD (K.id1 D)) (K.tensHom (K.tensHom (K.id1 D) uD) (K.id1 D))) =
        RW (Cell.mk' pm.hom) (K.tensHom (K.comp1 mD (K.tensHom (K.id1 D) uD)) (K.id1 D)) := by
      rw [K.tensHom_comp1, K.comp1_id1]
    rw [e10, e3, e2, e1]
    all_goals (try (first | rfl | (simp (maxDischargeDepth := 20) only [src_mk, tgt_mk, src_ID, tgt_ID, src_LW, tgt_LW, src_RW, tgt_RW, src_TT, tgt_TT, src_VV, tgt_VV, K.comp1_assoc, K.comp1_id1, K.id1_comp1, tensHom_comp1_assoc, K.tensHom_comp1, K.tensHom_id1]; done) | (simp (maxDischargeDepth := 20) [caL, caR, caU, caV, CA.comp, CA.tens, CA.ofAdj, αi, lui, ρi, CA.iso, CA.idA, K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, comp1_cancel (K.luInv_lu _), comp1_cancel (K.lu_luInv _), K.luInv_lu, K.lu_luInv, comp1_cancel (K.ρInv_ρ _), comp1_cancel (K.ρ_ρInv _), K.ρInv_ρ, K.ρ_ρInv, K.tensHom_id1, αInv_nat1_assoc, lu_nat1_assoc, K.lu_nat1, ρ_nat1_assoc, K.ρ_nat1]; done) | (simp (maxDischargeDepth := 20) [caL, caR, caU, caV, CA.comp, CA.tens, CA.ofAdj, αi, lui, ρi, CA.iso, CA.idA, K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, comp1_cancel (K.luInv_lu _), comp1_cancel (K.lu_luInv _), K.luInv_lu, K.lu_luInv, comp1_cancel (K.ρInv_ρ _), comp1_cancel (K.ρ_ρInv _), K.ρInv_ρ, K.ρ_ρInv, ← K.tensHom_id1, tensHom_idid_comp, comp_tensHom_idid, α_push, α_push0, αInv_push, αInv_push0, lu_nat1_assoc, K.lu_nat1, ρ_nat1_assoc, K.ρ_nat1]; done) | (simp (maxDischargeDepth := 20) [caL, caR, caU, caV, CA.comp, CA.tens, CA.ofAdj, αi, lui, ρi, CA.iso, CA.idA, K.comp1_assoc, comp1_cancel (K.αInv_α _ _ _), comp1_cancel (K.α_αInv _ _ _), K.αInv_α, K.α_αInv, K.id1_comp1, K.comp1_id1, tensHom_comp1_assoc, K.tensHom_comp1, comp1_cancel (K.luInv_lu _), comp1_cancel (K.lu_luInv _), K.luInv_lu, K.lu_luInv, comp1_cancel (K.ρInv_ρ _), comp1_cancel (K.ρ_ρInv _), K.ρInv_ρ, K.ρ_ρInv, K.tensHom_id1, αInv_nat1_assoc, α_nat1_assoc, K.α_nat1, αInv_nat1, lu_nat1_assoc, K.lu_nat1, ρ_nat1_assoc, K.ρ_nat1]; done)))

theorem algDD_strong : IsStrongAlgMorphism K (algDD algC ff pm pu) algC ι pm pu := by
  refine ⟨?_, ff.lwhisker_reflect _, ff.lwhisker_reflect _⟩
  show K.vcomp (eqToTwo _) (K.lwhisker ι (ff.reflect (θA algC pm).hom)) = _
  rw [ff.lwhisker_reflect]
  exact eqToTwo_cancel _ _

theorem strong_unique (algD' : PseudoAlgebra K D) (hm : algD'.m = mD) (hu : algD'.u = uD)
    (H : IsStrongAlgMorphism K algD' algC ι (hm ▸ pm) (hu ▸ pu)) :
    (hm ▸ algD'.assoc.hom : K.TwoHom _ _) = (algDD algC ff pm pu).assoc.hom ∧
    (hm ▸ hu ▸ algD'.unitL.hom : K.TwoHom _ _) = (algDD algC ff pm pu).unitL.hom ∧
    (hm ▸ hu ▸ algD'.unitR.hom : K.TwoHom _ _) = (algDD algC ff pm pu).unitR.hom := by
  obtain ⟨m', u', a', l', r', _, _⟩ := algD'
  simp only at hm hu
  subst hm hu
  have S := algDD_strong algC ff pm pu
  refine ⟨?_, ?_, ?_⟩
  · apply ff_inj ff
    apply eqToTwo_left_inj (K.comp1_assoc ι m' (K.comp1 (K.tensHom (K.id1 D) m') (K.α D D D))).symm
    exact H.1.trans S.1.symm
  · apply ff_inj ff
    exact H.2.1.trans S.2.1.symm
  · apply ff_inj ff
    exact H.2.2.trans S.2.2.symm

end algD

end OMA.X152W5

open OMA.S_mo_331519 in
theorem OMA.solution : type_of% @OMA.S_mo_331519.main := by
  refine ⟨?_, OMA.X152W5.part2⟩
  intro K IsContinuous C D coalg m u adjΔ adjε ι ff mD uD pm pu
  refine ⟨OMA.X152W5.algCC coalg adjΔ adjε, OMA.X152W5.algDD (OMA.X152W5.algCC coalg adjΔ adjε) ff pm pu,
    rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, ?_⟩, ?_, fun h => h⟩
  · exact OMA.X152W5.algDD_strong (OMA.X152W5.algCC coalg adjΔ adjε) ff pm pu
  intro algD' hCm hCu hDm hDu hDm' hDu' H
  obtain ⟨m', u', a', l', r', p', t'⟩ := algD'
  simp only at hDm' hDu'
  subst hDm' hDu'
  have S := OMA.X152W5.algDD_strong (OMA.X152W5.algCC coalg adjΔ adjε) ff pm pu
  refine ⟨?_, ?_, ?_⟩
  · apply OMA.X152W5.ff_inj ff
    apply OMA.X152W5.eqToTwo_left_inj (K.comp1_assoc ι m' (K.comp1 (K.tensHom (K.id1 D) m') (K.α D D D))).symm
    exact S.1.trans H.1.symm
  · apply OMA.X152W5.ff_inj ff
    exact S.2.1.trans H.2.1.symm
  · apply OMA.X152W5.ff_inj ff
    exact S.2.2.trans H.2.2.symm
