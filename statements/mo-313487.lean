import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_313487

/-- A small category with objects and morphisms in Type 0. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ a : Obj, Hom a a
  comp : ∀ {a b c : Obj}, Hom a b → Hom b c → Hom a c
  id_comp : ∀ {a b : Obj} (f : Hom a b), comp (id a) f = f
  comp_id : ∀ {a b : Obj} (f : Hom a b), comp f (id b) = f
  comp_assoc : ∀ {a b c d : Obj} (f : Hom a b) (g : Hom b c) (h : Hom c d),
    comp (comp f g) h = comp f (comp g h)

/-- A presheaf on A: a contravariant functor A^op → Type. -/
structure Presheaf (A : SmallCat) where
  obj : A.Obj → Type
  map : ∀ {a b : A.Obj}, A.Hom a b → obj b → obj a
  map_id : ∀ {a : A.Obj} (x : obj a), map (A.id a) x = x
  map_comp : ∀ {a b c : A.Obj} (f : A.Hom a b) (g : A.Hom b c) (x : obj c),
    map (A.comp f g) x = map f (map g x)

/-- A natural transformation between presheaves on A. -/
structure NatTrans {A : SmallCat} (P Q : Presheaf A) where
  app : ∀ a : A.Obj, P.obj a → Q.obj a
  natural : ∀ {a b : A.Obj} (f : A.Hom a b) (x : P.obj b),
    app a (P.map f x) = Q.map f (app b x)

/-- Identity natural transformation on a presheaf. -/
def NatTrans.id {A : SmallCat} (P : Presheaf A) : NatTrans P P where
  app _ x := x
  natural _ _ := rfl

/-- Composition of natural transformations between presheaves. -/
def NatTrans.comp {A : SmallCat} {P Q R : Presheaf A}
    (α : NatTrans P Q) (β : NatTrans Q R) : NatTrans P R where
  app a x := β.app a (α.app a x)
  natural f x := by rw [α.natural f x, β.natural f]

/-- Isomorphism of presheaves on A. -/
structure PshIso {A : SmallCat} (P Q : Presheaf A) where
  hom : NatTrans P Q
  inv : NatTrans Q P
  hom_inv : NatTrans.comp hom inv = NatTrans.id P
  inv_hom : NatTrans.comp inv hom = NatTrans.id Q

/-- Predicate that a presheaf natural transformation is an isomorphism. -/
def IsPshIso {A : SmallCat} {P Q : Presheaf A} (α : NatTrans P Q) : Prop :=
  ∃ β : NatTrans Q P, NatTrans.comp α β = NatTrans.id P ∧ NatTrans.comp β α = NatTrans.id Q

/-- A copresheaf on A: a covariant functor A → Type. -/
structure CoPresheaf (A : SmallCat) where
  obj : A.Obj → Type
  map : ∀ {a b : A.Obj}, A.Hom a b → obj a → obj b
  map_id : ∀ {a : A.Obj} (x : obj a), map (A.id a) x = x
  map_comp : ∀ {a b c : A.Obj} (f : A.Hom a b) (g : A.Hom b c) (x : obj a),
    map (A.comp f g) x = map g (map f x)

/-- A natural transformation between copresheaves on A. -/
structure CoNatTrans {A : SmallCat} (F G : CoPresheaf A) where
  app : ∀ a : A.Obj, F.obj a → G.obj a
  natural : ∀ {a b : A.Obj} (f : A.Hom a b) (x : F.obj a),
    app b (F.map f x) = G.map f (app a x)

/-- Identity natural transformation on a copresheaf. -/
def CoNatTrans.id {A : SmallCat} (F : CoPresheaf A) : CoNatTrans F F where
  app _ x := x
  natural _ _ := rfl

/-- Composition of natural transformations between copresheaves. -/
def CoNatTrans.comp {A : SmallCat} {F G H : CoPresheaf A}
    (α : CoNatTrans F G) (β : CoNatTrans G H) : CoNatTrans F H where
  app a x := β.app a (α.app a x)
  natural f x := by rw [α.natural f x, β.natural f]

/-- Isomorphism of copresheaves on A. -/
structure CoPshIso {A : SmallCat} (F G : CoPresheaf A) where
  hom : CoNatTrans F G
  inv : CoNatTrans G F
  hom_inv : CoNatTrans.comp hom inv = CoNatTrans.id F
  inv_hom : CoNatTrans.comp inv hom = CoNatTrans.id G

/-- Representable presheaf y_A(a) = Hom_A(-, a). -/
def yoneda (A : SmallCat) (a : A.Obj) : Presheaf A where
  obj x := A.Hom x a
  map f g := A.comp f g
  map_id g := A.id_comp g
  map_comp f g h := A.comp_assoc f g h

/-- Action of the Yoneda embedding on morphisms. -/
def yonedaHom (A : SmallCat) {a b : A.Obj} (f : A.Hom a b) :
    NatTrans (yoneda A a) (yoneda A b) where
  app _ g := A.comp g f
  natural h g := A.comp_assoc h g f

/-- Corepresentable copresheaf coy_A(a) = Hom_A(a, -). -/
def coyoneda (A : SmallCat) (a : A.Obj) : CoPresheaf A where
  obj x := A.Hom a x
  map f g := A.comp g f
  map_id g := A.comp_id g
  map_comp f g h := (A.comp_assoc h f g).symm

/-- Contravariant action of coyoneda on morphisms. -/
def coyonedaHom (A : SmallCat) {a b : A.Obj} (f : A.Hom a b) :
    CoNatTrans (coyoneda A b) (coyoneda A a) where
  app _ g := A.comp f g
  natural h g := (A.comp_assoc f g h).symm

/-- Isbell conjugate O(F)(a) := NatTrans F (y_A a), a copresheaf on A. -/
def isbellO (A : SmallCat) (F : Presheaf A) : CoPresheaf A where
  obj a := NatTrans F (yoneda A a)
  map f α := NatTrans.comp α (yonedaHom A f)
  map_id α := by
    cases α with
    | mk app nat =>
      simp only [NatTrans.comp, yonedaHom]
      congr 1
      funext x u
      exact A.comp_id (app x u)
  map_comp f g α := by
    cases α with
    | mk app nat =>
      simp only [NatTrans.comp, yonedaHom]
      congr 1
      funext x u
      exact (A.comp_assoc (app x u) f g).symm

/-- Contravariant action of isbellO on presheaf morphisms. -/
def isbellOMap (A : SmallCat) {F₁ F₂ : Presheaf A} (α : NatTrans F₁ F₂) :
    CoNatTrans (isbellO A F₂) (isbellO A F₁) where
  app _ β := NatTrans.comp α β
  natural _ _ := rfl

/-- Isbell spectrum Spec(G)(a) := CoNatTrans G (coy_A a), a presheaf on A. -/
def isbellSpec (A : SmallCat) (G : CoPresheaf A) : Presheaf A where
  obj a := CoNatTrans G (coyoneda A a)
  map f β := CoNatTrans.comp β (coyonedaHom A f)
  map_id β := by
    cases β with
    | mk app nat =>
      simp only [CoNatTrans.comp, coyonedaHom]
      congr 1
      funext x u
      exact A.id_comp (app x u)
  map_comp f g β := by
    cases β with
    | mk app nat =>
      simp only [CoNatTrans.comp, coyonedaHom]
      congr 1
      funext x u
      exact A.comp_assoc f g (app x u)

/-- Contravariant action of isbellSpec on copresheaf morphisms. -/
def isbellSpecMap (A : SmallCat) {G₁ G₂ : CoPresheaf A} (β : CoNatTrans G₁ G₂) :
    NatTrans (isbellSpec A G₂) (isbellSpec A G₁) where
  app _ α := CoNatTrans.comp β α
  natural _ _ := rfl

/-- Naturality-bundled Isbell adjunction O ⊣ Spec^op between Psh(A) and CoPsh(A). -/
structure IsbellAdjunction (A : SmallCat) where
  homEquiv : ∀ (F : Presheaf A) (G : CoPresheaf A),
    CoNatTrans G (isbellO A F) ≃ NatTrans F (isbellSpec A G)
  natural_left : ∀ {F₁ F₂ : Presheaf A} {G : CoPresheaf A}
      (α : NatTrans F₁ F₂) (φ : CoNatTrans G (isbellO A F₂)),
    (homEquiv F₁ G) (CoNatTrans.comp φ (isbellOMap A α)) =
      NatTrans.comp α ((homEquiv F₂ G) φ)
  natural_right : ∀ {F : Presheaf A} {G₁ G₂ : CoPresheaf A}
      (β : CoNatTrans G₁ G₂) (φ : CoNatTrans G₂ (isbellO A F)),
    (homEquiv F G₁) (CoNatTrans.comp β φ) =
      NatTrans.comp ((homEquiv F G₂) φ) (isbellSpecMap A β)

/-- Isbell completion unit η^Isb_F : F → Spec(O(F)). -/
def isbellUnit (A : SmallCat) (F : Presheaf A) :
    NatTrans F (isbellSpec A (isbellO A F)) where
  app a x :=
    { app := fun _ α => α.app a x
      natural := fun _ _ => rfl }
  natural {a b} f x := by
    simp only [isbellSpec, CoNatTrans.comp, coyonedaHom]
    congr 1
    funext c α
    exact α.natural f x

/-- A covariant functor on the presheaf category Psh(A) → Type. -/
structure CoFunOnPsh (A : SmallCat) where
  obj : Presheaf A → Type
  map : ∀ {P Q : Presheaf A}, NatTrans P Q → obj P → obj Q
  map_id : ∀ {P : Presheaf A} (x : obj P), map (NatTrans.id P) x = x
  map_comp : ∀ {P Q R : Presheaf A} (α : NatTrans P Q) (β : NatTrans Q R) (x : obj P),
    map (NatTrans.comp α β) x = map β (map α x)

/-- A contravariant functor on the presheaf category Psh(A)^op → Type. -/
structure ContraFunOnPsh (A : SmallCat) where
  obj : Presheaf A → Type
  map : ∀ {P Q : Presheaf A}, NatTrans P Q → obj Q → obj P
  map_id : ∀ {P : Presheaf A} (x : obj P), map (NatTrans.id P) x = x
  map_comp : ∀ {P Q R : Presheaf A} (α : NatTrans P Q) (β : NatTrans Q R) (x : obj R),
    map (NatTrans.comp α β) x = map α (map β x)

/-- Covariant representable Hom_{Psh(A)}(F, -) : Psh(A) → Type. -/
def corepOnPsh (A : SmallCat) (F : Presheaf A) : CoFunOnPsh A where
  obj H := NatTrans F H
  map β α := NatTrans.comp α β
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- Contravariant representable Hom_{Psh(A)}(-, G) : Psh(A)^op → Type. -/
def repOnPsh (A : SmallCat) (G : Presheaf A) : ContraFunOnPsh A where
  obj H := NatTrans H G
  map α β := NatTrans.comp α β
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- Unidetermined multiplication T(η_A) on covariant functors: restriction along yoneda A. -/
def restrictCoAlongYoneda (A : SmallCat) (Φ : CoFunOnPsh A) : CoPresheaf A where
  obj a := Φ.obj (yoneda A a)
  map f x := Φ.map (yonedaHom A f) x
  map_id {a} x := by
    have hid : yonedaHom A (A.id a) = NatTrans.id (yoneda A a) := by
      simp only [yonedaHom, NatTrans.id]
      congr 1
      funext y g
      exact A.comp_id g
    rw [hid, Φ.map_id]
  map_comp {a b c} f g x := by
    have hcomp : yonedaHom A (A.comp f g) =
        NatTrans.comp (yonedaHom A f) (yonedaHom A g) := by
      simp only [yonedaHom, NatTrans.comp]
      congr 1
      funext y h
      exact (A.comp_assoc h f g).symm
    rw [hcomp, Φ.map_comp]

/-- Unidetermined multiplication T(η_A) on contravariant functors: restriction along yoneda A. -/
def restrictContraAlongYoneda (A : SmallCat) (Ψ : ContraFunOnPsh A) : Presheaf A where
  obj a := Ψ.obj (yoneda A a)
  map f x := Ψ.map (yonedaHom A f) x
  map_id {a} x := by
    have hid : yonedaHom A (A.id a) = NatTrans.id (yoneda A a) := by
      simp only [yonedaHom, NatTrans.id]
      congr 1
      funext y g
      exact A.comp_id g
    rw [hid, Ψ.map_id]
  map_comp {a b c} f g x := by
    have hcomp : yonedaHom A (A.comp f g) =
        NatTrans.comp (yonedaHom A f) (yonedaHom A g) := by
      simp only [yonedaHom, NatTrans.comp]
      congr 1
      funext y h
      exact (A.comp_assoc h f g).symm
    rw [hcomp, Ψ.map_comp]

/-- A preorder-enriched category (2-category with thin hom-categories) for lax-idempotent monads. -/
structure PosetCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ A : Obj, Hom A A
  comp : ∀ {A B C : Obj}, Hom B C → Hom A B → Hom A C
  id_comp : ∀ {A B : Obj} (f : Hom A B), comp (id B) f = f
  comp_id : ∀ {A B : Obj} (f : Hom A B), comp f (id A) = f
  comp_assoc : ∀ {A B C D : Obj} (h : Hom C D) (g : Hom B C) (f : Hom A B),
    comp (comp h g) f = comp h (comp g f)
  le : ∀ {A B : Obj}, Hom A B → Hom A B → Prop
  le_refl : ∀ {A B : Obj} (f : Hom A B), le f f
  le_trans : ∀ {A B : Obj} {f g h : Hom A B}, le f g → le g h → le f h
  comp_mono : ∀ {A B C : Obj} {g₁ g₂ : Hom B C} {f₁ f₂ : Hom A B},
    le g₁ g₂ → le f₁ f₂ → le (comp g₁ f₁) (comp g₂ f₂)

/-- Internal adjunction l ⊣ r in a preorder-enriched category. -/
def PosetCat.Adj (K : PosetCat) {A B : K.Obj} (l : K.Hom A B) (r : K.Hom B A) : Prop :=
  K.le (K.id A) (K.comp r l) ∧ K.le (K.comp l r) (K.id B)

/-- A unidetermined lax-idempotent contravariant monad T : K^coop → K reversing both 1-cells and 2-cells,
with multiplication μ_A := T(η_A) determined by the unit η_A. -/
structure UnideterminedLaxIdemMonad (K : PosetCat) where
  T : K.Obj → K.Obj
  Tmap : ∀ {A B : K.Obj}, K.Hom A B → K.Hom (T B) (T A)
  Tmap_id : ∀ A : K.Obj, Tmap (K.id A) = K.id (T A)
  Tmap_comp : ∀ {A B C : K.Obj} (g : K.Hom B C) (f : K.Hom A B),
    Tmap (K.comp g f) = K.comp (Tmap f) (Tmap g)
  Tmap_anti : ∀ {A B : K.Obj} {f g : K.Hom A B}, K.le f g → K.le (Tmap g) (Tmap f)
  η : ∀ A : K.Obj, K.Hom A (T A)
  IsAlg : ∀ {A : K.Obj}, K.Hom (T A) A → Prop
  lax_idem : ∀ {A : K.Obj} (a : K.Hom (T A) A), IsAlg a → K.Adj a (η A)

/-- Multiplication μ_A := T(η_A) : T(TA) → TA of a unidetermined monad. -/
def UnideterminedLaxIdemMonad.μ {K : PosetCat} (M : UnideterminedLaxIdemMonad K)
    (A : K.Obj) : K.Hom (M.T (M.T A)) (M.T A) :=
  M.Tmap (M.η A)

/-- Terminal small category OneCat. -/
def OneCat : SmallCat where
  Obj := Unit
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- Non-representable 2-element presheaf on OneCat. -/
def boolPsh : Presheaf OneCat where
  obj _ := Bool
  map _ b := b
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- Concrete preorder-enriched category with one object, morphisms Int under addition,
and 2-cells given by standard integer order (≤). -/
def IntPosetCat : PosetCat where
  Obj := Unit
  Hom _ _ := Int
  id _ := 0
  comp g f := g + f
  id_comp f := Int.zero_add f
  comp_id f := Int.add_zero f
  comp_assoc h g f := Int.add_assoc h g f
  le f g := f ≤ g
  le_refl f := Int.le_refl f
  le_trans h1 h2 := Int.le_trans h1 h2
  comp_mono hg hf := Int.add_le_add hg hf

/-- Concrete 2-cell-reversing unidetermined lax-idempotent monad on IntPosetCat:
Tmap f := -f reverses both 1-cell composition and 2-cell order, η := 0, μ := -0 = 0. -/
def intUnideterminedMonad : UnideterminedLaxIdemMonad IntPosetCat where
  T _ := ()
  Tmap f := Int.neg f
  Tmap_id _ := rfl
  Tmap_comp g f := by
    let g' : Int := g
    let f' : Int := f
    exact (@Int.neg_add g' f').trans (Int.add_comm (-g') (-f'))
  Tmap_anti hle := Int.neg_le_neg hle
  η _ := (0 : Int)
  IsAlg a := a = (0 : Int)
  lax_idem a ha := by
    subst ha
    exact ⟨Int.le_refl (0 : Int), Int.le_refl (0 : Int)⟩

/-- Main theorem for mo-313487 (Isbell duality and unidetermined lax-idempotent monads):
(1a) Isbell duality adjunction O ⊣ Spec^op on any small category A;
(1b) Action on representables O(y_A a) ≅ coy_A a, Spec(coy_A a) ≅ y_A a, and
     Isbell self-duality of all representables (η^Isb_{y_A a} is an isomorphism);
(1c) Serendipitous connection: restricting the covariant representable Hom_{Psh(A)}(F, -)
     along the Yoneda embedding y_A (the unidetermined multiplication T(η_A)) recovers
     the Isbell conjugate O(F), while restricting Hom_{Psh(A)}(-, G) recovers G;
(1d) For any 2-cell-reversing unidetermined lax-idempotent monad M on a PosetCat K,
     every algebra a satisfies T(a) ⊣ μ_A and any two algebras are mutually order-isomorphic;
(2a) Positive witnesses: representable y(()) on OneCat is Isbell-self-dual, and
     intUnideterminedMonad admits an explicit algebra satisfying a ⊣ η and T(a) ⊣ μ;
(2b) Contrast witness: the non-representable 2-element presheaf boolPsh on OneCat is
     strictly not Isbell-self-dual (¬ IsPshIso (isbellUnit OneCat boolPsh)). -/
theorem main :
    -- (1a) Full Isbell adjunction O ⊣ Spec^op on any small category A
    (∀ A : SmallCat, Nonempty (IsbellAdjunction A)) ∧
    -- (1b) Representable compatibility and Isbell self-duality of representables
    (∀ (A : SmallCat) (a : A.Obj),
      Nonempty (CoPshIso (isbellO A (yoneda A a)) (coyoneda A a)) ∧
      Nonempty (PshIso (isbellSpec A (coyoneda A a)) (yoneda A a)) ∧
      IsPshIso (isbellUnit A (yoneda A a))) ∧
    -- (1c) Serendipitous connection: restriction along y_A recovers O(F) and G
    (∀ (A : SmallCat) (F : Presheaf A),
      Nonempty (CoPshIso (restrictCoAlongYoneda A (corepOnPsh A F)) (isbellO A F))) ∧
    (∀ (A : SmallCat) (G : Presheaf A),
      Nonempty (PshIso (restrictContraAlongYoneda A (repOnPsh A G)) G)) ∧
    -- (1d) Unidetermined lax-idempotent monads: T(a) ⊣ μ_A and algebra uniqueness
    (∀ (K : PosetCat) (M : UnideterminedLaxIdemMonad K) (A : K.Obj)
        (a a' : K.Hom (M.T A) A),
      M.IsAlg a → M.IsAlg a' →
      K.Adj (M.Tmap a) (M.μ A) ∧ K.le a a' ∧ K.le a' a) ∧
    -- (2a) Positive witnesses
    (IsPshIso (isbellUnit OneCat (yoneda OneCat ())) ∧
      ∃ a : IntPosetCat.Hom (intUnideterminedMonad.T ()) (),
        intUnideterminedMonad.IsAlg a ∧
        IntPosetCat.Adj a (intUnideterminedMonad.η ()) ∧
        IntPosetCat.Adj (intUnideterminedMonad.Tmap a) (intUnideterminedMonad.μ ())) ∧
    -- (2b) Contrast witness: boolPsh on OneCat is not Isbell-self-dual
    (¬ IsPshIso (isbellUnit OneCat boolPsh)) := by
  sorry

end OMA.S_mo_313487
