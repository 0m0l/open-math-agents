import OMAStatements.S_mo_106451
open OMA.S_mo_106451
open CategoryTheory MonoidalCategory Simplicial Opposite Cof
namespace Example106451
noncomputable section
-- In simplicial degree d use d+1 Boolean coordinates. Only the all-true
-- vector has nonidentity arrows. Reindexing preserves that vector.
structure Obj (n : ℕ) where
  val : Fin n → Bool
structure Arrow {n : ℕ} (x y : Obj n) where
  z : ℤ
  same : x = y
  allowed : z = 0 ∨ ∀ i, x.val i = true

variable {n : ℕ}
lemma Arrow.ext {x y : Obj n} {f g : Arrow x y} (h : f.z = g.z) : f = g := by
  cases f; cases g; simp_all

instance cat (n : ℕ) : Category.{0} (Obj n) where
  Hom := Arrow
  id x := ⟨0,rfl,.inl rfl⟩
  comp f g := ⟨f.z + g.z, f.same.trans g.same, by
    rcases f.allowed with h|h
    · rcases g.allowed with k|k
      · exact .inl (by rw [h,k,add_zero])
      · exact .inr (f.same.symm ▸ k)
    · exact .inr h⟩
  id_comp := by intros; apply Arrow.ext; exact zero_add _
  comp_id := by intros; apply Arrow.ext; exact add_zero _
  assoc := by intros; apply Arrow.ext; exact add_assoc _ _ _
def botO (n : ℕ) : Obj n := ⟨fun _ => false⟩
def topO (n : ℕ) : Obj n := ⟨fun _ => true⟩
def joinO (x y : Obj n) : Obj n := ⟨x.val ⊔ y.val⟩
def plus {x y u v : Obj n} (f : Arrow x y) (g : Arrow u v) :
    Arrow (joinO x u) (joinO y v) :=
  ⟨f.z + g.z, congrArg₂ joinO f.same g.same, by
    rcases f.allowed with h|h
    · rcases g.allowed with k|k
      · exact .inl (by rw [h,k,add_zero])
      · right; intro i; change (x.val i ⊔ u.val i) = true; rw [k]; cases x.val i <;> rfl
    · right; intro i; change (x.val i ⊔ u.val i) = true; rw [h]; rfl⟩
def ident {x y : Obj n} (h : x = y) : x ≅ y where
  hom := ⟨0,h,.inl rfl⟩
  inv := ⟨0,h.symm,.inl rfl⟩
  hom_inv_id := by apply Arrow.ext; rfl
  inv_hom_id := by apply Arrow.ext; rfl
instance str (n : ℕ) : MonoidalCategoryStruct (Obj n) where
  tensorObj := joinO
  tensorUnit := botO n
  tensorHom := plus
  whiskerLeft x {_ _} f := plus (𝟙 x) f
  whiskerRight f y := plus f (𝟙 y)
  associator _ _ _ := ident (congrArg Obj.mk (sup_assoc _ _ _))
  leftUnitor _ := ident (congrArg Obj.mk (bot_sup_eq _))
  rightUnitor _ := ident (congrArg Obj.mk (sup_bot_eq _))
def label {x y : Obj n} (f : x ⟶ y) : ℤ := Arrow.z f
lemma extZ {x y : Obj n} {f g : x ⟶ y} (h : label f = label g) : f = g := Arrow.ext h
@[simp] lemma lid (x : Obj n) : label (𝟙 x) = 0 := rfl
@[simp] lemma lc {x y z : Obj n} (f : x ⟶ y) (g : y ⟶ z) :
    label (f ≫ g) = label f + label g := rfl
@[simp] lemma ltens {x y u v : Obj n} (f : x ⟶ y) (g : u ⟶ v) :
    label (f ⊗ₘ g) = label f + label g := rfl
@[simp] lemma ll (x : Obj n) {y z : Obj n} (f : y ⟶ z) : label (x ◁ f) = label f :=
  zero_add (label f)
@[simp] lemma lr {x y : Obj n} (f : x ⟶ y) (z : Obj n) : label (f ▷ z) = label f :=
  add_zero _
@[simp] lemma la (x y z : Obj n) : label (α_ x y z).hom = 0 := rfl
@[simp] lemma lai (x y z : Obj n) : label (α_ x y z).inv = 0 := rfl
@[simp] lemma lu (x : Obj n) : label (λ_ x).hom = 0 := rfl
@[simp] lemma ru (x : Obj n) : label (ρ_ x).hom = 0 := rfl
instance mon (n : ℕ) : MonoidalCategory (Obj n) where
  tensorHom_def := by
    intros; apply extZ; simp only [lc,lid,ltens,ll,lr,la,lai,lu,ru] <;> abel
  id_tensorHom_id := by
    intros; apply extZ; simp only [lc,lid,ltens,ll,lr,la,lai,lu,ru] <;> abel
  tensorHom_comp_tensorHom := by
    intros; apply extZ; simp only [lc,lid,ltens,ll,lr,la,lai,lu,ru] <;> abel
  whiskerLeft_id := by
    intros; apply extZ; simp only [lc,lid,ltens,ll,lr,la,lai,lu,ru] <;> abel
  id_whiskerRight := by
    intros; apply extZ; simp only [lc,lid,ltens,ll,lr,la,lai,lu,ru] <;> abel
  associator_naturality := by
    intros; apply extZ; simp only [lc,lid,ltens,ll,lr,la,lai,lu,ru] <;> abel
  leftUnitor_naturality := by
    intros; apply extZ; simp only [lc,lid,ltens,ll,lr,la,lai,lu,ru] <;> abel
  rightUnitor_naturality := by
    intros; apply extZ; simp only [lc,lid,ltens,ll,lr,la,lai,lu,ru] <;> abel
  pentagon := by
    intros; apply extZ; simp only [lc,lid,ltens,ll,lr,la,lai,lu,ru] <;> abel
  triangle := by
    intros; apply extZ; simp only [lc,lid,ltens,ll,lr,la,lai,lu,ru] <;> abel

def swap (x y : Obj n) : x ⊗ y ≅ y ⊗ x := ident (congrArg Obj.mk (sup_comm x.val y.val))
@[simp] lemma ls (x y : Obj n) : label (swap x y).hom = 0 := rfl
instance sym (n : ℕ) : SymmetricCategory (Obj n) where
  braiding := swap
  braiding_naturality_right := by intros; apply extZ; simp only [lc,ll,lr,ls,zero_add,add_zero]
  braiding_naturality_left := by intros; apply extZ; simp only [lc,ll,lr,ls,zero_add,add_zero]
  hexagon_forward := by intros; apply extZ; rfl
  hexagon_reverse := by intros; apply extZ; rfl
  symmetry := by intros; apply extZ; rfl

variable {m : ℕ}
def pull (q : Fin m → Fin n) : Obj n ⥤ Obj m where
  obj x := ⟨x.val ∘ q⟩
  map f := ⟨label f, congrArg (fun x : Obj n => Obj.mk (x.val ∘ q)) (Arrow.same f),
    (Arrow.allowed f).imp_right fun h i => h (q i)⟩
  map_id _ := by apply extZ; rfl
  map_comp _ _ := by apply extZ; rfl

def core (q : Fin m → Fin n) : (pull q).CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left := by intros; apply extZ; exact (add_zero _).trans (zero_add _).symm
  μIso_hom_natural_right := by intros; apply extZ; exact (add_zero _).trans (zero_add _).symm
  associativity := by intros; apply extZ; rfl
  left_unitality := by intros; apply extZ; rfl
  right_unitality := by intros; apply extZ; rfl

def braided (q : Fin m → Fin n) : (pull q).Braided where
  toMonoidal := (core q).toMonoidal
  braided := by intros; apply extZ; rfl

def X : D ⥤ Cat.{0,0} where
  obj i := Cat.of (Obj (i.unop.len + 1))
  map f := (pull f.unop.toOrderHom).toCatHom
  map_id _ := by apply Cat.Hom.ext; rfl
  map_comp _ _ := by apply Cat.Hom.ext; rfl
abbrev Pt := Discrete PUnit.{1}
def incl (n : ℕ) : Pt ⥤ Obj (n+1) := (Functor.const Pt).obj (botO _)
lemma fullIncl (n : ℕ) : (incl n).Full where
  map_surjective {a b} f := by
    have hab : a = b := Subsingleton.elim _ _
    subst b
    refine ⟨𝟙 _, ?_⟩
    apply extZ
    rcases Arrow.allowed f with h|h
    · exact h.symm
    · have : false = true := h 0; contradiction

lemma pointContract : ContractibleSpace (SSet.toTop.obj (nerve Pt)) := by
  have h : Limits.IsTerminal (nerve Pt) := by
    apply Limits.IsTerminal.ofUniqueHom (fun _ => SSet.const (vertex (default : Pt)))
    intro Z f
    apply NatTrans.ext
    funext i
    apply ConcreteCategory.hom_ext
    intro t
    refine ComposableArrows.ext ?_ ?_
    · intro; exact @Subsingleton.elim Pt _ _ _
    · intros; exact Subsingleton.elim _ _
  let e := TopCat.homeoOfIso (SSet.toTop.mapIso
    (h.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀))
  have : Subsingleton (SSet.toTop.obj (nerve Pt)) := e.injective.subsingleton
  have : Nonempty (SSet.toTop.obj (nerve Pt)) := ⟨e.symm default⟩
  infer_instance

def input : Input where
  X := X
  mon i := mon _
  sym i := sym _
  maps f := braided f.unop.toOrderHom
  id_coherence _ := by rfl
  comp_coherence _ _ := by rfl
  A _ := Cat.of Pt
  F i := incl i.unop.len
  full i := fullIncl _
  contract _ := pointContract
  cof n x := by
    change Obj (n+1) at x
    let t : Obj (n+2) := ⟨Fin.cons (α := fun _ => Bool) false x.val⟩
    refine ⟨botO _, (default : Pt), t, 0, ?_, ?_⟩
    · change Obj.mk (t.val ∘ (Fin.succAbove 0)) = joinO x (botO _)
      apply congrArg Obj.mk
      funext i
      change t.val (Fin.succAbove 0 i) = (x.val i ⊔ false)
      rw [Fin.zero_succAbove]
      simp only [t,Fin.cons_succ]
      cases x.val i <;> rfl
    · rfl

-- With zero coordinates the category has one object with automorphisms ℤ.
-- The section is an ordinary functor. Only the projection needs to
-- preserve the monoidal unit.
abbrev B := nerve (Obj 0)
def proj (n : ℕ) := pull (n := n) (m := 0) Fin.elim0
def sectionB (n : ℕ) : Obj 0 ⥤ Obj n where
  obj _ := topO _
  map f := ⟨label f,rfl,.inr fun _ => rfl⟩
  map_id _ := by apply extZ; rfl
  map_comp _ _ := by apply extZ; rfl
instance : Subsingleton (Obj 0) where
  allEq _ _ := congrArg Obj.mk (funext fun i => Fin.elim0 i)
lemma leq {x y : Obj n} (h : x = y) : label (eqToHom h) = 0 := by subst y; rfl
lemma pathExt {k : ℕ} {s t : ComposableArrows (Obj n) k}
    (ho : ∀ i, s.obj i = t.obj i)
    (hm : ∀ i j (f : i ⟶ j), label (s.map f) = label (t.map f)) : s = t := by
  refine CategoryTheory.Functor.ext ho ?_
  intros i j f
  apply extZ
  simp only [lc,leq,zero_add,add_zero,hm]

lemma back (n : ℕ) : nerveMap (sectionB n) ≫ nerveMap (proj n) = 𝟙 B := by
  apply NatTrans.ext; funext i; apply ConcreteCategory.hom_ext; intro t
  apply pathExt
  · intro; exact Subsingleton.elim _ _
  · intros; rfl

-- Translation by the top element realizes the idempotent projecting
-- onto this section. Thus localization can be checked in every degree.
lemma shift (n : ℕ) : nerveMap (tensorLeft (topO n)) =
    nerveMap (proj n) ≫ nerveMap (sectionB n) := by
  apply NatTrans.ext; funext i; apply ConcreteCategory.hom_ext; intro t
  apply pathExt
  · intro; rfl
  · intros; exact zero_add _

lemma extB {U : Space} {f g : U ⟶ B}
    (h : ∀ (i : D) (t : U.obj i) (a b : Fin (i.unop.len+1)) (w : a ⟶ b),
      label ((f.app i t).map w) = label ((g.app i t).map w)) : f = g := by
  apply NatTrans.ext; funext i; apply ConcreteCategory.hom_ext; intro t
  exact pathExt (fun _ => Subsingleton.elim _ _) (h i t)
lemma htEq {U V : Space} {f g : U ⟶ V} (h : f = g) : ht f g := by
  subst g; exact .refl _
instance subV : Subsingleton (B _⦋0⦌) :=
  ⟨fun _ _ => ComposableArrows.ext₀ (Subsingleton.elim _ _)⟩
instance subP : Subsingleton (SSet.π₀ B) where
  allEq a b := by
    obtain ⟨x,rfl⟩ := SSet.π₀.mk_surjective a
    obtain ⟨y,rfl⟩ := SSet.π₀.mk_surjective b
    rw [Subsingleton.elim x y]

abbrev mu := mulN (Obj 0)
lemma leftB (a : B _⦋0⦌) : pair (SSet.const a) (𝟙 B) ≫ mu = 𝟙 B := by
  rw [Subsingleton.elim a (vertex (botO 0))]
  apply extB
  intro i t u v w
  exact zero_add (label (t.map w))
lemma rightB (a : B _⦋0⦌) : pair (𝟙 B) (SSet.const a) ≫ mu = 𝟙 B := by
  rw [Subsingleton.elim a (vertex (botO 0))]
  apply extB
  intro i t u v w
  exact add_zero (label (t.map w))

lemma complete (n : ℕ) : Completion (nerveMap (proj n)) mu := by
  refine ⟨htEq (leftB _),htEq (rightB _),?_,?_,htEq ?_,?_,?_,?_,?_⟩
  · intro U a b
    apply htEq; apply extB
    intro i t u v w
    exact add_comm (label ((a.app i t).map w)) (label ((b.app i t).map w))
  · intro U a b c
    apply htEq; apply extB
    intro i t u v w
    exact add_assoc (label ((a.app i t).map w)) (label ((b.app i t).map w))
      (label ((c.app i t).map w))
  · apply extB; intros; rfl
  · intro a; exact ⟨a,Subsingleton.elim _ _,Subsingleton.elim _ _⟩
  · intro a; exact ⟨topO _,topO _,Subsingleton.elim _ _⟩
  · intro x y _; exact ⟨topO _,rfl⟩
  · intro R inst k
    let r := ModuleCat.of R R
    constructor
    · intro b
      refine ⟨topO n, SSet.homologyMap (nerveMap (sectionB n)) r k b, ?_⟩
      have e := SSet.homologyMap_comp _ _ _ (nerveMap (sectionB n)) (nerveMap (proj n)) r k
      rw [back, SSet.homologyMap_id] at e
      rw [leftB, SSet.homologyMap_id]
      exact ConcreteCategory.congr_hom e b
    · intro a b h
      refine ⟨topO n, ?_⟩
      rw [shift, SSet.homologyMap_comp]
      exact congrArg (fun t => SSet.homologyMap (nerveMap (sectionB n)) r k t) h

abbrev K : Diagram := (Functor.const D).obj B
def unitK : input.X ⋙ nerveFunctor ⟶ K where
  app i := nerveMap (proj (i.unop.len+1))
  naturality i j f := by apply extB; intros; rfl
def model : KModel input where
  K := K
  η := unitK
  mul _ := mu
  completion i := complete _
  compatible f := by apply htEq; apply extB; intros; rfl

-- Triviality of all integral 1-cocycles, invariant under either
-- orientation of a weak equivalence.
abbrev G := Multiplicative ℤ
def Vanish (U : Space) : Prop :=
  ∀ (x : U _⦋0⦌) (a : U _⦋1⦌ → G), Flat U a → Gauge U x a (fun _ => 1)

lemma invariant {U V : Space} (h : Weak U V) : Vanish U ↔ Vanish V := by
  obtain ⟨f,hπ,hf,_⟩ := h
  constructor
  · intro hu y b hb
    obtain ⟨p,_⟩ := hπ.2 (SSet.π₀.mk y)
    obtain ⟨x,_⟩ := SSet.π₀.mk_surjective p
    have hp : Flat U (fun e => b (f.app _ e)) := by
      intro t
      simp only [SSet.δ_naturality_apply]
      exact hb _
    obtain ⟨u,_,he⟩ := (hf G x).2 b (fun _ => 1) hb (by intro; simp) (hu x _ hp)
    refine ⟨fun v => u v * (u y)⁻¹, mul_inv_cancel _, ?_⟩
    intro e
    rw [← mul_assoc, he, mul_one, mul_one]
  · intro hv x a ha
    obtain ⟨b,hb,u,hu,he⟩ := (hf G x).1 a ha
    obtain ⟨v,hv',hk⟩ := hv (f.app _ x) b hb
    refine ⟨fun t => u t * v (f.app _ t), by simp only [hu,hv',one_mul], ?_⟩
    intro e
    simp only [SSet.δ_naturality_apply]
    rw [← mul_assoc, he, mul_assoc, hk, mul_assoc]

lemma transport {U V : Space} (h : SameType U V) : Vanish U ↔ Vanish V := by
  induction h with
  | rel _ _ e => exact invariant e
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

lemma discreteSide : Vanish (components K) := by
  intro x a ha
  refine ⟨fun _ => 1, rfl, ?_⟩
  intro e
  have he : ∀ i : Fin 3, (components K).δ i e = e := fun _ =>
    @Subsingleton.elim (SSet.π₀ B) subP _ _
  have h := ha (show (components K) _⦋2⦌ from e)
  simp only [he] at h
  have h' : a e = 1 := mul_left_cancel (h.trans (mul_one _).symm)
  rw [h']

def coc (e : B _⦋1⦌) : G := Multiplicative.ofAdd (label e.hom)
lemma flatCoc : Flat B coc := by
  intro t
  obtain ⟨x,y,z,f,g,rfl⟩ := ComposableArrows.mk₂_surjective t
  rw [nerve.δ₂_mk₂_eq, nerve.δ₀_mk₂_eq, nerve.δ₁_mk₂_eq]
  rfl
lemma nonzero : ¬ Vanish (diag K) := by
  intro h
  obtain ⟨u,_,hu⟩ := h (vertex (botO 0)) coc flatCoc
  let f : Arrow (botO 0) (botO 0) := ⟨1,rfl,.inr fun i => Fin.elim0 i⟩
  let e : B _⦋1⦌ := ComposableArrows.mk₁ f
  have q : coc e * u (B.δ 0 e) = u (B.δ 1 e) * 1 := hu e
  rw [Subsingleton.elim (B.δ 1 e) (B.δ 0 e),mul_one] at q
  have bad : coc e = 1 := mul_right_cancel (q.trans (one_mul _).symm)
  exact one_ne_zero (α := ℤ) (congrArg Multiplicative.toAdd bad)

end
end Example106451

open Example106451
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_106451.main) := by
  intro h
  exact nonzero ((transport (h input model)).mpr discreteSide)
