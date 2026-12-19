import Mathlib.Init

/-!
# Day Convolution for Prederivators (MathOverflow 290023)

We formalize from first principles:
1. The strict 2-category of small categories (`SmallCat`), small prederivators,
   small monoidal prederivators, large categories (`LargeCat`), monoidal
   structures (`MonStructureOn`), large prederivators (`LargePrederivator`),
   monoidal prederivators (`MonPrederivStructureOn`), shifted prederivators `V^J`,
   and the internal hom `[[X, V]]` of pseudonatural transformations and
   modifications, together with its pointwise monoidal structure.
2. The canonical set-valued monoidal prederivator `vSetLargePrederiv`
   (`I ↦ Fun(I, Type)`), the strict internal hom prederivator
   `internalHomVSetPrederiv X`, the Yoneda morphism `y : X^op → [[X, VSet]]`
   (with Groth opposite `X^op(J) = X(J^op)^op`), and the prederivator Yoneda
   lemma via ends (`YonedaEnd`).
3. The Day convolution monoidal prederivator structure `(*, I_*)` on
   `internalHomVSetPrederiv X`, its Im-Kelly universal property
   `Mod(P * Q, R) ≃ Mod(P ⊠ Q, R ∘ ⊕)`, and strong monoidality of the Yoneda
   morphism `y_J : (X(J^op)^op, ⊕) → ([[X, VSet]](J), *)` (including associativity
   and left/right unitality coherence).
4. A non-degenerate separation benchmark on a concrete small monoidal prederivator
   showing that Day convolution `*` is strictly distinct from the pointwise
   monoidal product `⊗_pt`.
-/

namespace OMA.S_mo_290023

/-! ### 1. Strict 2-Category of Small Categories -/

structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ a : Obj, Hom a a
  comp : ∀ {a b c : Obj}, Hom b c → Hom a b → Hom a c
  id_comp : ∀ {a b : Obj} (f : Hom a b), comp (id b) f = f
  comp_id : ∀ {a b : Obj} (f : Hom a b), comp f (id a) = f
  comp_assoc : ∀ {a b c d : Obj} (h : Hom c d) (g : Hom b c) (f : Hom a b),
    comp (comp h g) f = comp h (comp g f)

def SmallCat.eqToHom {C : SmallCat} {a b : C.Obj} (h : a = b) : C.Hom a b :=
  h ▸ C.id a

abbrev SmallCat.op (C : SmallCat) : SmallCat where
  Obj := C.Obj
  Hom := fun a b => C.Hom b a
  id := C.id
  comp := fun g f => C.comp f g
  id_comp := fun f => C.comp_id f
  comp_id := fun f => C.id_comp f
  comp_assoc := fun h g f => (C.comp_assoc f g h).symm

structure SmallIso {C : SmallCat} (a b : C.Obj) where
  hom : C.Hom a b
  inv : C.Hom b a
  hom_inv : C.comp inv hom = C.id a
  inv_hom : C.comp hom inv = C.id b

structure CatFunctor (I J : SmallCat) where
  obj : I.Obj → J.Obj
  map : ∀ {a b : I.Obj}, I.Hom a b → J.Hom (obj a) (obj b)
  map_id : ∀ a : I.Obj, map (I.id a) = J.id (obj a)
  map_comp : ∀ {a b c : I.Obj} (g : I.Hom b c) (f : I.Hom a b),
    map (I.comp g f) = J.comp (map g) (map f)

abbrev CatFunctor.id (I : SmallCat) : CatFunctor I I where
  obj := fun a => a
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

def CatFunctor.comp {I J K : SmallCat} (G : CatFunctor J K) (F : CatFunctor I J) :
    CatFunctor I K where
  obj := fun a => G.obj (F.obj a)
  map := fun f => G.map (F.map f)
  map_id := fun a => by rw [F.map_id, G.map_id]
  map_comp := fun g f => by rw [F.map_comp, G.map_comp]

structure CatNatTrans {I J : SmallCat} (F G : CatFunctor I J) where
  app : ∀ a : I.Obj, J.Hom (F.obj a) (G.obj a)
  naturality : ∀ {a b : I.Obj} (f : I.Hom a b),
    J.comp (G.map f) (app a) = J.comp (app b) (F.map f)

def CatNatTrans.id {I J : SmallCat} (F : CatFunctor I J) : CatNatTrans F F where
  app := fun a => J.id (F.obj a)
  naturality := fun f => by rw [J.comp_id, J.id_comp]

def CatNatTrans.vcomp {I J : SmallCat} {F G H : CatFunctor I J}
    (β : CatNatTrans G H) (α : CatNatTrans F G) : CatNatTrans F H where
  app := fun a => J.comp (β.app a) (α.app a)
  naturality := fun f => by
    rw [← J.comp_assoc, β.naturality, J.comp_assoc, α.naturality, ← J.comp_assoc]

def CatNatTrans.whiskerL {I J K : SmallCat} (H : CatFunctor J K)
    {F G : CatFunctor I J} (α : CatNatTrans F G) :
    CatNatTrans (CatFunctor.comp H F) (CatFunctor.comp H G) where
  app := fun a => H.map (α.app a)
  naturality := fun f => by
    dsimp only [CatFunctor.comp]
    rw [← H.map_comp, α.naturality, H.map_comp]

def CatNatTrans.whiskerR {I J K : SmallCat} {F G : CatFunctor J K}
    (α : CatNatTrans F G) (H : CatFunctor I J) :
    CatNatTrans (CatFunctor.comp F H) (CatFunctor.comp G H) where
  app := fun a => α.app (H.obj a)
  naturality := fun f => α.naturality (H.map f)

def unitCat : SmallCat where
  Obj := PUnit
  Hom := fun _ _ => PUnit
  id := fun _ => PUnit.unit
  comp := fun _ _ => PUnit.unit
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

abbrev prodCat (I J : SmallCat) : SmallCat where
  Obj := I.Obj × J.Obj
  Hom := fun a b => I.Hom a.1 b.1 × J.Hom a.2 b.2
  id := fun a => (I.id a.1, J.id a.2)
  comp := fun g f => (I.comp g.1 f.1, J.comp g.2 f.2)
  id_comp := fun f => Prod.ext (I.id_comp f.1) (J.id_comp f.2)
  comp_id := fun f => Prod.ext (I.comp_id f.1) (J.comp_id f.2)
  comp_assoc := fun h g f => Prod.ext (I.comp_assoc h.1 g.1 f.1) (J.comp_assoc h.2 g.2 f.2)

abbrev prodFunctor {I₁ I₂ J₁ J₂ : SmallCat}
    (F : CatFunctor I₁ I₂) (G : CatFunctor J₁ J₂) :
    CatFunctor (prodCat I₁ J₁) (prodCat I₂ J₂) where
  obj := fun a => (F.obj a.1, G.obj a.2)
  map := fun f => (F.map f.1, G.map f.2)
  map_id := fun a => Prod.ext (F.map_id a.1) (G.map_id a.2)
  map_comp := fun g f => Prod.ext (F.map_comp g.1 f.1) (G.map_comp g.2 f.2)

def prodNatTrans {I₁ I₂ J₁ J₂ : SmallCat}
    {F₁ F₂ : CatFunctor I₁ I₂} {G₁ G₂ : CatFunctor J₁ J₂}
    (α : CatNatTrans F₁ F₂) (β : CatNatTrans G₁ G₂) :
    CatNatTrans (prodFunctor F₁ G₁) (prodFunctor F₂ G₂) where
  app := fun a => (α.app a.1, β.app a.2)
  naturality := fun f => Prod.ext (α.naturality f.1) (β.naturality f.2)

def pointFunctor {I : SmallCat} (i : I.Obj) : CatFunctor unitCat I where
  obj := fun _ => i
  map := fun _ => I.id i
  map_id := fun _ => rfl
  map_comp := fun _ _ => (I.id_comp (I.id i)).symm

def pointNatTrans {I : SmallCat} {i₁ i₂ : I.Obj} (f : I.Hom i₁ i₂) :
    CatNatTrans (pointFunctor i₁) (pointFunctor i₂) where
  app := fun _ => f
  naturality := fun _ => by
    dsimp only [pointFunctor]
    rw [I.id_comp, I.comp_id]

/-! ### 2. Large Categories, Monoidal Structures, and Strong Monoidal Functors -/

structure Equiv1 (α β : Type 1) : Type 1 where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ x : α, invFun (toFun x) = x
  right_inv : ∀ y : β, toFun (invFun y) = y

structure LargeCat where
  Obj : Type 1
  Hom : Obj → Obj → Type 1
  id : ∀ a : Obj, Hom a a
  comp : ∀ {a b c : Obj}, Hom b c → Hom a b → Hom a c
  id_comp : ∀ {a b : Obj} (f : Hom a b), comp (id b) f = f
  comp_id : ∀ {a b : Obj} (f : Hom a b), comp f (id a) = f
  comp_assoc : ∀ {a b c d : Obj} (h : Hom c d) (g : Hom b c) (f : Hom a b),
    comp (comp h g) f = comp h (comp g f)

def LargeCat.eqToHom {C : LargeCat} {a b : C.Obj} (h : a = b) : C.Hom a b :=
  h ▸ C.id a

structure LargeIso {C : LargeCat} (a b : C.Obj) : Type 1 where
  hom : C.Hom a b
  inv : C.Hom b a
  hom_inv : C.comp inv hom = C.id a
  inv_hom : C.comp hom inv = C.id b

structure LargeFunctor (C D : LargeCat) : Type 1 where
  obj : C.Obj → D.Obj
  map : ∀ {a b : C.Obj}, C.Hom a b → D.Hom (obj a) (obj b)
  map_id : ∀ a : C.Obj, map (C.id a) = D.id (obj a)
  map_comp : ∀ {a b c : C.Obj} (g : C.Hom b c) (f : C.Hom a b),
    map (C.comp g f) = D.comp (map g) (map f)

structure SmallToLargeFunctor (C : SmallCat) (D : LargeCat) : Type 1 where
  obj : C.Obj → D.Obj
  map : ∀ {a b : C.Obj}, C.Hom a b → D.Hom (obj a) (obj b)
  map_id : ∀ a : C.Obj, map (C.id a) = D.id (obj a)
  map_comp : ∀ {a b c : C.Obj} (g : C.Hom b c) (f : C.Hom a b),
    map (C.comp g f) = D.comp (map g) (map f)

structure MonSmallCat extends SmallCat where
  tensorObj : Obj → Obj → Obj
  tensorHom : ∀ {a₁ b₁ a₂ b₂ : Obj}, Hom a₁ b₁ → Hom a₂ b₂ → Hom (tensorObj a₁ a₂) (tensorObj b₁ b₂)
  tensor_id : ∀ a b : Obj, tensorHom (id a) (id b) = id (tensorObj a b)
  tensor_comp : ∀ {a₁ b₁ c₁ a₂ b₂ c₂ : Obj}
      (g₁ : Hom b₁ c₁) (f₁ : Hom a₁ b₁) (g₂ : Hom b₂ c₂) (f₂ : Hom a₂ b₂),
    tensorHom (comp g₁ f₁) (comp g₂ f₂) = comp (tensorHom g₁ g₂) (tensorHom f₁ f₂)
  unitObj : Obj
  assoc : ∀ a b c : Obj,
    @SmallIso toSmallCat (tensorObj (tensorObj a b) c) (tensorObj a (tensorObj b c))
  assoc_nat : ∀ {a₁ b₁ a₂ b₂ a₃ b₃ : Obj} (f : Hom a₁ b₁) (g : Hom a₂ b₂) (h : Hom a₃ b₃),
    comp (tensorHom f (tensorHom g h)) (assoc a₁ a₂ a₃).hom =
      comp (assoc b₁ b₂ b₃).hom (tensorHom (tensorHom f g) h)
  leftUnitor : ∀ a : Obj, @SmallIso toSmallCat (tensorObj unitObj a) a
  leftUnitor_nat : ∀ {a b : Obj} (f : Hom a b),
    comp f (leftUnitor a).hom = comp (leftUnitor b).hom (tensorHom (id unitObj) f)
  rightUnitor : ∀ a : Obj, @SmallIso toSmallCat (tensorObj a unitObj) a
  rightUnitor_nat : ∀ {a b : Obj} (f : Hom a b),
    comp f (rightUnitor a).hom = comp (rightUnitor b).hom (tensorHom f (id unitObj))
  pentagon : ∀ a b c d : Obj,
    comp (tensorHom (id a) (assoc b c d).hom)
      (comp (assoc a (tensorObj b c) d).hom (tensorHom (assoc a b c).hom (id d))) =
      comp (assoc a b (tensorObj c d)).hom (assoc (tensorObj a b) c d).hom
  triangle : ∀ a b : Obj,
    comp (tensorHom (id a) (leftUnitor b).hom) (assoc a unitObj b).hom =
      tensorHom (rightUnitor a).hom (id b)

structure MonStructureOn (C : LargeCat) : Type 1 where
  tensorObj : C.Obj → C.Obj → C.Obj
  tensorHom : ∀ {a₁ b₁ a₂ b₂ : C.Obj}, C.Hom a₁ b₁ → C.Hom a₂ b₂ →
    C.Hom (tensorObj a₁ a₂) (tensorObj b₁ b₂)
  tensor_id : ∀ a b : C.Obj, tensorHom (C.id a) (C.id b) = C.id (tensorObj a b)
  tensor_comp : ∀ {a₁ b₁ c₁ a₂ b₂ c₂ : C.Obj}
      (g₁ : C.Hom b₁ c₁) (f₁ : C.Hom a₁ b₁) (g₂ : C.Hom b₂ c₂) (f₂ : C.Hom a₂ b₂),
    tensorHom (C.comp g₁ f₁) (C.comp g₂ f₂) = C.comp (tensorHom g₁ g₂) (tensorHom f₁ f₂)
  unitObj : C.Obj
  assoc : ∀ a b c : C.Obj,
    @LargeIso C (tensorObj (tensorObj a b) c) (tensorObj a (tensorObj b c))
  assoc_nat : ∀ {a₁ b₁ a₂ b₂ a₃ b₃ : C.Obj} (f : C.Hom a₁ b₁) (g : C.Hom a₂ b₂) (h : C.Hom a₃ b₃),
    C.comp (tensorHom f (tensorHom g h)) (assoc a₁ a₂ a₃).hom =
      C.comp (assoc b₁ b₂ b₃).hom (tensorHom (tensorHom f g) h)
  leftUnitor : ∀ a : C.Obj, @LargeIso C (tensorObj unitObj a) a
  leftUnitor_nat : ∀ {a b : C.Obj} (f : C.Hom a b),
    C.comp f (leftUnitor a).hom = C.comp (leftUnitor b).hom (tensorHom (C.id unitObj) f)
  rightUnitor : ∀ a : C.Obj, @LargeIso C (tensorObj a unitObj) a
  rightUnitor_nat : ∀ {a b : C.Obj} (f : C.Hom a b),
    C.comp f (rightUnitor a).hom = C.comp (rightUnitor b).hom (tensorHom f (C.id unitObj))
  pentagon : ∀ a b c d : C.Obj,
    C.comp (tensorHom (C.id a) (assoc b c d).hom)
      (C.comp (assoc a (tensorObj b c) d).hom (tensorHom (assoc a b c).hom (C.id d))) =
      C.comp (assoc a b (tensorObj c d)).hom (assoc (tensorObj a b) c d).hom
  triangle : ∀ a b : C.Obj,
    C.comp (tensorHom (C.id a) (leftUnitor b).hom) (assoc a unitObj b).hom =
      tensorHom (rightUnitor a).hom (C.id b)

def MonSmallCat.op (C : MonSmallCat) : MonSmallCat where
  Obj := C.Obj
  Hom := fun a b => C.Hom b a
  id := C.id
  comp := fun g f => C.comp f g
  id_comp := fun f => C.comp_id f
  comp_id := fun f => C.id_comp f
  comp_assoc := fun h g f => (C.comp_assoc f g h).symm
  tensorObj := C.tensorObj
  tensorHom := fun f g => C.tensorHom f g
  tensor_id := C.tensor_id
  tensor_comp := fun g₁ f₁ g₂ f₂ => C.tensor_comp f₁ g₁ f₂ g₂
  unitObj := C.unitObj
  assoc := fun a b c =>
    { hom := (C.assoc a b c).inv
      inv := (C.assoc a b c).hom
      hom_inv := (C.assoc a b c).hom_inv
      inv_hom := (C.assoc a b c).inv_hom }
  assoc_nat := fun f g h => by
    have h1 := C.assoc_nat f g h
    have h2 := congrArg (fun k => C.comp (C.assoc _ _ _).inv (C.comp k (C.assoc _ _ _).inv)) h1
    rw [C.comp_assoc (C.tensorHom f (C.tensorHom g h)), (C.assoc _ _ _).inv_hom, C.comp_id] at h2
    rw [← C.comp_assoc (C.assoc _ _ _).inv, ← C.comp_assoc (C.assoc _ _ _).inv,
        (C.assoc _ _ _).hom_inv, C.id_comp] at h2
    exact h2
  leftUnitor := fun a =>
    { hom := (C.leftUnitor a).inv
      inv := (C.leftUnitor a).hom
      hom_inv := (C.leftUnitor a).hom_inv
      inv_hom := (C.leftUnitor a).inv_hom }
  leftUnitor_nat := fun f => by
    have h1 := C.leftUnitor_nat f
    have h2 := congrArg (fun k => C.comp (C.leftUnitor _).inv (C.comp k (C.leftUnitor _).inv)) h1
    rw [C.comp_assoc f, (C.leftUnitor _).inv_hom, C.comp_id] at h2
    rw [← C.comp_assoc (C.leftUnitor _).inv, ← C.comp_assoc (C.leftUnitor _).inv,
        (C.leftUnitor _).hom_inv, C.id_comp] at h2
    exact h2
  rightUnitor := fun a =>
    { hom := (C.rightUnitor a).inv
      inv := (C.rightUnitor a).hom
      hom_inv := (C.rightUnitor a).hom_inv
      inv_hom := (C.rightUnitor a).inv_hom }
  rightUnitor_nat := fun f => by
    have h1 := C.rightUnitor_nat f
    have h2 := congrArg (fun k => C.comp (C.rightUnitor _).inv (C.comp k (C.rightUnitor _).inv)) h1
    rw [C.comp_assoc f, (C.rightUnitor _).inv_hom, C.comp_id] at h2
    rw [← C.comp_assoc (C.rightUnitor _).inv, ← C.comp_assoc (C.rightUnitor _).inv,
        (C.rightUnitor _).hom_inv, C.id_comp] at h2
    exact h2
  pentagon := fun a b c d => by
    have hp := C.pentagon a b c d
    have hL : C.comp (C.tensorHom (C.assoc a b c).inv (C.id d))
        (C.comp (C.assoc a (C.tensorObj b c) d).inv
          (C.comp (C.tensorHom (C.id a) (C.assoc b c d).inv)
            (C.comp (C.tensorHom (C.id a) (C.assoc b c d).hom)
              (C.comp (C.assoc a (C.tensorObj b c) d).hom (C.tensorHom (C.assoc a b c).hom (C.id d)))))) =
        C.id _ := by
      rw [← C.comp_assoc (C.tensorHom (C.id a) (C.assoc b c d).inv),
          ← C.tensor_comp, C.id_comp, (C.assoc b c d).hom_inv, C.tensor_id, C.id_comp,
          ← C.comp_assoc (C.assoc a (C.tensorObj b c) d).inv, (C.assoc a (C.tensorObj b c) d).hom_inv,
          C.id_comp, ← C.tensor_comp, (C.assoc a b c).hom_inv, C.id_comp, C.tensor_id]
    rw [hp] at hL
    have hR := congrArg (fun k => C.comp k (C.comp (C.assoc (C.tensorObj a b) c d).inv
        (C.assoc a b (C.tensorObj c d)).inv)) hL
    rw [C.id_comp] at hR
    rw [C.comp_assoc, C.comp_assoc, C.comp_assoc,
        C.comp_assoc (C.assoc a b (C.tensorObj c d)).hom,
        ← C.comp_assoc (C.assoc (C.tensorObj a b) c d).hom,
        (C.assoc (C.tensorObj a b) c d).inv_hom, C.id_comp,
        (C.assoc a b (C.tensorObj c d)).inv_hom, C.comp_id] at hR
    rw [← C.comp_assoc] at hR
    exact hR
  triangle := fun a b => by
    have ht := C.triangle a b
    have h1 := congrArg (fun k => C.comp (C.assoc a C.unitObj b).inv
        (C.comp (C.tensorHom (C.id a) (C.leftUnitor b).inv) k)) ht
    rw [← C.comp_assoc (C.tensorHom (C.id a) (C.leftUnitor b).inv),
        ← C.tensor_comp, C.id_comp, (C.leftUnitor b).hom_inv, C.tensor_id, C.id_comp,
        (C.assoc a C.unitObj b).hom_inv] at h1
    have h2 := congrArg (fun k => C.comp k (C.tensorHom (C.rightUnitor a).inv (C.id b))) h1
    rw [C.id_comp, C.comp_assoc, C.comp_assoc, ← C.tensor_comp,
        (C.rightUnitor a).inv_hom, C.id_comp, C.tensor_id, C.comp_id] at h2
    exact h2.symm

structure StrongMonFunctorOn (C : MonSmallCat) {D : LargeCat} (MD : MonStructureOn D)
    (F : SmallToLargeFunctor C.toSmallCat D) : Type 1 where
  mu : ∀ a b : C.Obj,
    @LargeIso D (MD.tensorObj (F.obj a) (F.obj b)) (F.obj (C.tensorObj a b))
  mu_nat : ∀ {a₁ b₁ a₂ b₂ : C.Obj} (f : C.Hom a₁ b₁) (g : C.Hom a₂ b₂),
    D.comp (F.map (C.tensorHom f g)) (mu a₁ a₂).hom =
      D.comp (mu b₁ b₂).hom (MD.tensorHom (F.map f) (F.map g))
  eps : @LargeIso D MD.unitObj (F.obj C.unitObj)
  assoc_coh : ∀ a b c : C.Obj,
    D.comp (F.map (C.assoc a b c).hom)
      (D.comp (mu (C.tensorObj a b) c).hom (MD.tensorHom (mu a b).hom (D.id (F.obj c)))) =
      D.comp (mu a (C.tensorObj b c)).hom
        (D.comp (MD.tensorHom (D.id (F.obj a)) (mu b c).hom)
          (MD.assoc (F.obj a) (F.obj b) (F.obj c)).hom)
  leftUnit_coh : ∀ a : C.Obj,
    D.comp (F.map (C.leftUnitor a).hom)
      (D.comp (mu C.unitObj a).hom (MD.tensorHom eps.hom (D.id (F.obj a)))) =
      (MD.leftUnitor (F.obj a)).hom
  rightUnit_coh : ∀ a : C.Obj,
    D.comp (F.map (C.rightUnitor a).hom)
      (D.comp (mu a C.unitObj).hom (MD.tensorHom (D.id (F.obj a)) eps.hom)) =
      (MD.rightUnitor (F.obj a)).hom

/-! ### 3. Prederivators, Monoidal Prederivators, and Internal Hom -/

structure SmallPrederivator where
  cat : SmallCat → SmallCat
  pb : ∀ {I K : SmallCat}, CatFunctor I K → CatFunctor (cat K) (cat I)
  pb_id_obj : ∀ (I : SmallCat) (x : (cat I).Obj), (pb (CatFunctor.id I)).obj x = x
  pb_id_map : ∀ {I : SmallCat} {x y : (cat I).Obj} (f : (cat I).Hom x y),
    (pb (CatFunctor.id I)).map f =
      (cat I).comp (SmallCat.eqToHom (pb_id_obj I y).symm)
        ((cat I).comp f (SmallCat.eqToHom (pb_id_obj I x)))
  pb_comp_obj : ∀ {I K L : SmallCat} (v : CatFunctor K L) (u : CatFunctor I K)
      (x : (cat L).Obj),
    (pb (CatFunctor.comp v u)).obj x = (pb u).obj ((pb v).obj x)
  pb_comp_map : ∀ {I K L : SmallCat} (v : CatFunctor K L) (u : CatFunctor I K)
      {x y : (cat L).Obj} (f : (cat L).Hom x y),
    (pb (CatFunctor.comp v u)).map f =
      (cat I).comp (SmallCat.eqToHom (pb_comp_obj v u y).symm)
        ((cat I).comp ((pb u).map ((pb v).map f)) (SmallCat.eqToHom (pb_comp_obj v u x)))
  pb2 : ∀ {I K : SmallCat} {u v : CatFunctor I K},
    CatNatTrans u v → CatNatTrans (pb u) (pb v)
  pb2_id : ∀ {I K : SmallCat} (u : CatFunctor I K) (x : (cat K).Obj),
    (pb2 (CatNatTrans.id u)).app x = (cat I).id ((pb u).obj x)
  pb2_vcomp : ∀ {I K : SmallCat} {u v w : CatFunctor I K}
      (β : CatNatTrans v w) (α : CatNatTrans u v) (x : (cat K).Obj),
    (pb2 (CatNatTrans.vcomp β α)).app x =
      (cat I).comp ((pb2 β).app x) ((pb2 α).app x)
  pb2_whiskerL : ∀ {I J K : SmallCat} (v : CatFunctor J K) {u₁ u₂ : CatFunctor I J}
      (α : CatNatTrans u₁ u₂) (x : (cat K).Obj),
    (pb2 (CatNatTrans.whiskerL v α)).app x =
      (cat I).comp (SmallCat.eqToHom (pb_comp_obj v u₂ x).symm)
        ((cat I).comp ((pb2 α).app ((pb v).obj x)) (SmallCat.eqToHom (pb_comp_obj v u₁ x)))
  pb2_whiskerR : ∀ {I J K : SmallCat} {v₁ v₂ : CatFunctor J K}
      (α : CatNatTrans v₁ v₂) (u : CatFunctor I J) (x : (cat K).Obj),
    (pb2 (CatNatTrans.whiskerR α u)).app x =
      (cat I).comp (SmallCat.eqToHom (pb_comp_obj v₂ u x).symm)
        ((cat I).comp ((pb u).map ((pb2 α).app x)) (SmallCat.eqToHom (pb_comp_obj v₁ u x)))

structure SmallMonPrederivator where
  mcat : SmallCat → MonSmallCat
  pb : ∀ {I K : SmallCat}, CatFunctor I K → CatFunctor (mcat K).toSmallCat (mcat I).toSmallCat
  pb_id_obj : ∀ (I : SmallCat) (x : (mcat I).Obj), (pb (CatFunctor.id I)).obj x = x
  pb_id_map : ∀ {I : SmallCat} {x y : (mcat I).Obj} (f : (mcat I).Hom x y),
    (pb (CatFunctor.id I)).map f =
      (mcat I).comp (SmallCat.eqToHom (pb_id_obj I y).symm)
        ((mcat I).comp f (SmallCat.eqToHom (pb_id_obj I x)))
  pb_comp_obj : ∀ {I K L : SmallCat} (v : CatFunctor K L) (u : CatFunctor I K)
      (x : (mcat L).Obj),
    (pb (CatFunctor.comp v u)).obj x = (pb u).obj ((pb v).obj x)
  pb_comp_map : ∀ {I K L : SmallCat} (v : CatFunctor K L) (u : CatFunctor I K)
      {x y : (mcat L).Obj} (f : (mcat L).Hom x y),
    (pb (CatFunctor.comp v u)).map f =
      (mcat I).comp (SmallCat.eqToHom (pb_comp_obj v u y).symm)
        ((mcat I).comp ((pb u).map ((pb v).map f)) (SmallCat.eqToHom (pb_comp_obj v u x)))
  pb2 : ∀ {I K : SmallCat} {u v : CatFunctor I K},
    CatNatTrans u v → CatNatTrans (pb u) (pb v)
  pb2_id : ∀ {I K : SmallCat} (u : CatFunctor I K) (x : (mcat K).Obj),
    (pb2 (CatNatTrans.id u)).app x = (mcat I).id ((pb u).obj x)
  pb2_vcomp : ∀ {I K : SmallCat} {u v w : CatFunctor I K}
      (β : CatNatTrans v w) (α : CatNatTrans u v) (x : (mcat K).Obj),
    (pb2 (CatNatTrans.vcomp β α)).app x =
      (mcat I).comp ((pb2 β).app x) ((pb2 α).app x)
  pb2_whiskerL : ∀ {I J K : SmallCat} (v : CatFunctor J K) {u₁ u₂ : CatFunctor I J}
      (α : CatNatTrans u₁ u₂) (x : (mcat K).Obj),
    (pb2 (CatNatTrans.whiskerL v α)).app x =
      (mcat I).comp (SmallCat.eqToHom (pb_comp_obj v u₂ x).symm)
        ((mcat I).comp ((pb2 α).app ((pb v).obj x)) (SmallCat.eqToHom (pb_comp_obj v u₁ x)))
  pb2_whiskerR : ∀ {I J K : SmallCat} {v₁ v₂ : CatFunctor J K}
      (α : CatNatTrans v₁ v₂) (u : CatFunctor I J) (x : (mcat K).Obj),
    (pb2 (CatNatTrans.whiskerR α u)).app x =
      (mcat I).comp (SmallCat.eqToHom (pb_comp_obj v₂ u x).symm)
        ((mcat I).comp ((pb u).map ((pb2 α).app x)) (SmallCat.eqToHom (pb_comp_obj v₁ u x)))
  pb_tensor_obj : ∀ {I K : SmallCat} (u : CatFunctor I K) (x y : (mcat K).Obj),
    (pb u).obj ((mcat K).tensorObj x y) = (mcat I).tensorObj ((pb u).obj x) ((pb u).obj y)
  pb_tensor_map : ∀ {I K : SmallCat} (u : CatFunctor I K)
      {x₁ y₁ x₂ y₂ : (mcat K).Obj} (f : (mcat K).Hom x₁ y₁) (g : (mcat K).Hom x₂ y₂),
    (pb u).map ((mcat K).tensorHom f g) =
      (mcat I).comp (SmallCat.eqToHom (pb_tensor_obj u y₁ y₂).symm)
        ((mcat I).comp ((mcat I).tensorHom ((pb u).map f) ((pb u).map g))
          (SmallCat.eqToHom (pb_tensor_obj u x₁ x₂)))
  pb_unit_obj : ∀ {I K : SmallCat} (u : CatFunctor I K),
    (pb u).obj (mcat K).unitObj = (mcat I).unitObj
  pb_assoc : ∀ {I K : SmallCat} (u : CatFunctor I K) (a b c : (mcat K).Obj),
    (mcat I).comp (SmallCat.eqToHom (pb_tensor_obj u a ((mcat K).tensorObj b c)))
      ((mcat I).comp ((pb u).map ((mcat K).assoc a b c).hom)
        (SmallCat.eqToHom (pb_tensor_obj u ((mcat K).tensorObj a b) c).symm)) =
      (mcat I).comp ((mcat I).tensorHom ((mcat I).id ((pb u).obj a))
          (SmallCat.eqToHom (pb_tensor_obj u b c).symm))
        ((mcat I).comp ((mcat I).assoc ((pb u).obj a) ((pb u).obj b) ((pb u).obj c)).hom
          ((mcat I).tensorHom (SmallCat.eqToHom (pb_tensor_obj u a b))
            ((mcat I).id ((pb u).obj c))))
  pb_leftUnitor : ∀ {I K : SmallCat} (u : CatFunctor I K) (a : (mcat K).Obj),
    (mcat I).comp ((pb u).map ((mcat K).leftUnitor a).hom)
      (SmallCat.eqToHom (pb_tensor_obj u (mcat K).unitObj a).symm) =
      (mcat I).comp ((mcat I).leftUnitor ((pb u).obj a)).hom
        ((mcat I).tensorHom (SmallCat.eqToHom (pb_unit_obj u)) ((mcat I).id ((pb u).obj a)))
  pb_rightUnitor : ∀ {I K : SmallCat} (u : CatFunctor I K) (a : (mcat K).Obj),
    (mcat I).comp ((pb u).map ((mcat K).rightUnitor a).hom)
      (SmallCat.eqToHom (pb_tensor_obj u a (mcat K).unitObj).symm) =
      (mcat I).comp ((mcat I).rightUnitor ((pb u).obj a)).hom
        ((mcat I).tensorHom ((mcat I).id ((pb u).obj a)) (SmallCat.eqToHom (pb_unit_obj u)))
  pb2_tensor : ∀ {I K : SmallCat} {u v : CatFunctor I K} (α : CatNatTrans u v)
      (x y : (mcat K).Obj),
    (pb2 α).app ((mcat K).tensorObj x y) =
      (mcat I).comp (SmallCat.eqToHom (pb_tensor_obj v x y).symm)
        ((mcat I).comp ((mcat I).tensorHom ((pb2 α).app x) ((pb2 α).app y))
          (SmallCat.eqToHom (pb_tensor_obj u x y)))

abbrev SmallMonPrederivator.toSmallPrederivator (X : SmallMonPrederivator) : SmallPrederivator where
  cat := fun I => (X.mcat I).toSmallCat
  pb := X.pb
  pb_id_obj := X.pb_id_obj
  pb_id_map := X.pb_id_map
  pb_comp_obj := X.pb_comp_obj
  pb_comp_map := X.pb_comp_map
  pb2 := X.pb2
  pb2_id := X.pb2_id
  pb2_vcomp := X.pb2_vcomp
  pb2_whiskerL := X.pb2_whiskerL
  pb2_whiskerR := X.pb2_whiskerR

structure LargePrederivator : Type 2 where
  cat : SmallCat → LargeCat
  pb : ∀ {I K : SmallCat}, CatFunctor I K → LargeFunctor (cat K) (cat I)
  pb_id_obj : ∀ (I : SmallCat) (x : (cat I).Obj), (pb (CatFunctor.id I)).obj x = x
  pb_id_map : ∀ {I : SmallCat} {x y : (cat I).Obj} (f : (cat I).Hom x y),
    (pb (CatFunctor.id I)).map f =
      (cat I).comp (LargeCat.eqToHom (pb_id_obj I y).symm)
        ((cat I).comp f (LargeCat.eqToHom (pb_id_obj I x)))
  pb_comp_obj : ∀ {I K L : SmallCat} (v : CatFunctor K L) (u : CatFunctor I K)
      (x : (cat L).Obj),
    (pb (CatFunctor.comp v u)).obj x = (pb u).obj ((pb v).obj x)
  pb_comp_map : ∀ {I K L : SmallCat} (v : CatFunctor K L) (u : CatFunctor I K)
      {x y : (cat L).Obj} (f : (cat L).Hom x y),
    (pb (CatFunctor.comp v u)).map f =
      (cat I).comp (LargeCat.eqToHom (pb_comp_obj v u y).symm)
        ((cat I).comp ((pb u).map ((pb v).map f)) (LargeCat.eqToHom (pb_comp_obj v u x)))
  pb2 : ∀ {I K : SmallCat} {u v : CatFunctor I K},
    CatNatTrans u v → ∀ x : (cat K).Obj, (cat I).Hom ((pb u).obj x) ((pb v).obj x)
  pb2_nat : ∀ {I K : SmallCat} {u v : CatFunctor I K} (α : CatNatTrans u v)
      {x y : (cat K).Obj} (f : (cat K).Hom x y),
    (cat I).comp ((pb v).map f) (pb2 α x) = (cat I).comp (pb2 α y) ((pb u).map f)
  pb2_id : ∀ {I K : SmallCat} (u : CatFunctor I K) (x : (cat K).Obj),
    pb2 (CatNatTrans.id u) x = (cat I).id ((pb u).obj x)
  pb2_vcomp : ∀ {I K : SmallCat} {u v w : CatFunctor I K}
      (β : CatNatTrans v w) (α : CatNatTrans u v) (x : (cat K).Obj),
    pb2 (CatNatTrans.vcomp β α) x = (cat I).comp (pb2 β x) (pb2 α x)
  pb2_whiskerL : ∀ {I J K : SmallCat} (v : CatFunctor J K) {u₁ u₂ : CatFunctor I J}
      (α : CatNatTrans u₁ u₂) (x : (cat K).Obj),
    pb2 (CatNatTrans.whiskerL v α) x =
      (cat I).comp (LargeCat.eqToHom (pb_comp_obj v u₂ x).symm)
        ((cat I).comp (pb2 α ((pb v).obj x)) (LargeCat.eqToHom (pb_comp_obj v u₁ x)))
  pb2_whiskerR : ∀ {I J K : SmallCat} {v₁ v₂ : CatFunctor J K}
      (α : CatNatTrans v₁ v₂) (u : CatFunctor I J) (x : (cat K).Obj),
    pb2 (CatNatTrans.whiskerR α u) x =
      (cat I).comp (LargeCat.eqToHom (pb_comp_obj v₂ u x).symm)
        ((cat I).comp ((pb u).map (pb2 α x)) (LargeCat.eqToHom (pb_comp_obj v₁ u x)))

structure MonPrederivStructureOn (W : LargePrederivator) : Type 2 where
  mon : ∀ I : SmallCat, MonStructureOn (W.cat I)
  pb_tensor_obj : ∀ {I K : SmallCat} (u : CatFunctor I K) (x y : (W.cat K).Obj),
    (W.pb u).obj ((mon K).tensorObj x y) = (mon I).tensorObj ((W.pb u).obj x) ((W.pb u).obj y)
  pb_tensor_map : ∀ {I K : SmallCat} (u : CatFunctor I K)
      {x₁ y₁ x₂ y₂ : (W.cat K).Obj} (f : (W.cat K).Hom x₁ y₁) (g : (W.cat K).Hom x₂ y₂),
    (W.pb u).map ((mon K).tensorHom f g) =
      (W.cat I).comp (LargeCat.eqToHom (pb_tensor_obj u y₁ y₂).symm)
        ((W.cat I).comp ((mon I).tensorHom ((W.pb u).map f) ((W.pb u).map g))
          (LargeCat.eqToHom (pb_tensor_obj u x₁ x₂)))
  pb_unit_obj : ∀ {I K : SmallCat} (u : CatFunctor I K),
    (W.pb u).obj (mon K).unitObj = (mon I).unitObj
  pb2_tensor : ∀ {I K : SmallCat} {u v : CatFunctor I K} (α : CatNatTrans u v)
      (x y : (W.cat K).Obj),
    W.pb2 α ((mon K).tensorObj x y) =
      (W.cat I).comp (LargeCat.eqToHom (pb_tensor_obj v x y).symm)
        ((W.cat I).comp ((mon I).tensorHom (W.pb2 α x) (W.pb2 α y))
          (LargeCat.eqToHom (pb_tensor_obj u x y)))
  pb2_unit : ∀ {I K : SmallCat} {u v : CatFunctor I K} (α : CatNatTrans u v),
    W.pb2 α (mon K).unitObj =
      (W.cat I).comp (LargeCat.eqToHom (pb_unit_obj v).symm) (LargeCat.eqToHom (pb_unit_obj u))
  pb_assoc : ∀ {I K : SmallCat} (u : CatFunctor I K) (a b c : (W.cat K).Obj),
    (W.cat I).comp (LargeCat.eqToHom (pb_tensor_obj u a ((mon K).tensorObj b c)))
      ((W.cat I).comp ((W.pb u).map ((mon K).assoc a b c).hom)
        (LargeCat.eqToHom (pb_tensor_obj u ((mon K).tensorObj a b) c).symm)) =
      (W.cat I).comp ((mon I).tensorHom ((W.cat I).id ((W.pb u).obj a))
          (LargeCat.eqToHom (pb_tensor_obj u b c).symm))
        ((W.cat I).comp ((mon I).assoc ((W.pb u).obj a) ((W.pb u).obj b) ((W.pb u).obj c)).hom
          ((mon I).tensorHom (LargeCat.eqToHom (pb_tensor_obj u a b))
            ((W.cat I).id ((W.pb u).obj c))))
  pb_leftUnitor : ∀ {I K : SmallCat} (u : CatFunctor I K) (a : (W.cat K).Obj),
    (W.cat I).comp ((W.pb u).map ((mon K).leftUnitor a).hom)
      (LargeCat.eqToHom (pb_tensor_obj u (mon K).unitObj a).symm) =
      (W.cat I).comp ((mon I).leftUnitor ((W.pb u).obj a)).hom
        ((mon I).tensorHom (LargeCat.eqToHom (pb_unit_obj u)) ((W.cat I).id ((W.pb u).obj a)))
  pb_rightUnitor : ∀ {I K : SmallCat} (u : CatFunctor I K) (a : (W.cat K).Obj),
    (W.cat I).comp ((W.pb u).map ((mon K).rightUnitor a).hom)
      (LargeCat.eqToHom (pb_tensor_obj u a (mon K).unitObj).symm) =
      (W.cat I).comp ((mon I).rightUnitor ((W.pb u).obj a)).hom
        ((mon I).tensorHom ((W.cat I).id ((W.pb u).obj a)) (LargeCat.eqToHom (pb_unit_obj u)))

abbrev shiftPrederiv (W : LargePrederivator) (J : SmallCat) : LargePrederivator where
  cat := fun I => W.cat (prodCat I J)
  pb := fun u => W.pb (prodFunctor u (CatFunctor.id J))
  pb_id_obj := fun I x => W.pb_id_obj (prodCat I J) x
  pb_id_map := fun {_} {_ _} f => W.pb_id_map f
  pb_comp_obj := fun v u x => W.pb_comp_obj (prodFunctor v (CatFunctor.id J))
    (prodFunctor u (CatFunctor.id J)) x
  pb_comp_map := fun {_ _ _} v u {_ _} f => W.pb_comp_map (prodFunctor v (CatFunctor.id J))
    (prodFunctor u (CatFunctor.id J)) f
  pb2 := fun α x => W.pb2 (prodNatTrans α (CatNatTrans.id (CatFunctor.id J))) x
  pb2_nat := fun {_ _} {_ _} α {_ _} f => W.pb2_nat (prodNatTrans α (CatNatTrans.id (CatFunctor.id J))) f
  pb2_id := fun u x => W.pb2_id (prodFunctor u (CatFunctor.id J)) x
  pb2_vcomp := fun β α x => by
    have h := W.pb2_vcomp (prodNatTrans β (CatNatTrans.id (CatFunctor.id J)))
      (prodNatTrans α (CatNatTrans.id (CatFunctor.id J))) x
    have hcomp : CatNatTrans.vcomp (prodNatTrans β (CatNatTrans.id (CatFunctor.id J)))
        (prodNatTrans α (CatNatTrans.id (CatFunctor.id J))) =
        prodNatTrans (CatNatTrans.vcomp β α) (CatNatTrans.id (CatFunctor.id J)) := by
      cases β; cases α
      dsimp only [CatNatTrans.vcomp, prodNatTrans, CatNatTrans.id]
      congr 1; funext a; exact Prod.ext rfl (J.id_comp (J.id a.2))
    rw [hcomp] at h
    exact h
  pb2_whiskerL := fun {_ _ _} v {_ _} α x =>
    W.pb2_whiskerL (prodFunctor v (CatFunctor.id J))
      (prodNatTrans α (CatNatTrans.id (CatFunctor.id J))) x
  pb2_whiskerR := fun {_ _ _} {_ _} α u x =>
    W.pb2_whiskerR (prodNatTrans α (CatNatTrans.id (CatFunctor.id J)))
      (prodFunctor u (CatFunctor.id J)) x

/-! ### 4. Pseudonatural Transformations and Modifications -/

structure PsdNat (X : SmallPrederivator) (W : LargePrederivator) : Type 1 where
  comp : ∀ I : SmallCat, SmallToLargeFunctor (X.cat I) (W.cat I)
  psIso : ∀ {I K : SmallCat} (u : CatFunctor I K) (x : (X.cat K).Obj),
    @LargeIso (W.cat I) ((W.pb u).obj ((comp K).obj x)) ((comp I).obj ((X.pb u).obj x))
  psIso_nat : ∀ {I K : SmallCat} (u : CatFunctor I K) {x y : (X.cat K).Obj}
      (f : (X.cat K).Hom x y),
    (W.cat I).comp ((comp I).map ((X.pb u).map f)) (psIso u x).hom =
      (W.cat I).comp (psIso u y).hom ((W.pb u).map ((comp K).map f))
  psIso_id : ∀ (I : SmallCat) (x : (X.cat I).Obj),
    (W.cat I).comp ((comp I).map (SmallCat.eqToHom (X.pb_id_obj I x))) (psIso (CatFunctor.id I) x).hom =
      LargeCat.eqToHom (W.pb_id_obj I ((comp I).obj x))
  psIso_comp : ∀ {I K L : SmallCat} (v : CatFunctor K L) (u : CatFunctor I K) (x : (X.cat L).Obj),
    (W.cat I).comp ((comp I).map (SmallCat.eqToHom (X.pb_comp_obj v u x)))
      (psIso (CatFunctor.comp v u) x).hom =
      (W.cat I).comp (psIso u ((X.pb v).obj x)).hom
        ((W.cat I).comp ((W.pb u).map (psIso v x).hom)
          (LargeCat.eqToHom (W.pb_comp_obj v u ((comp L).obj x))))
  psIso_2cell : ∀ {I K : SmallCat} {u v : CatFunctor I K} (α : CatNatTrans u v)
      (x : (X.cat K).Obj),
    (W.cat I).comp ((comp I).map ((X.pb2 α).app x)) (psIso u x).hom =
      (W.cat I).comp (psIso v x).hom (W.pb2 α ((comp K).obj x))

structure Modification {X : SmallPrederivator} {W : LargePrederivator}
    (P Q : PsdNat X W) : Type 1 where
  app : ∀ (I : SmallCat) (x : (X.cat I).Obj),
    (W.cat I).Hom ((P.comp I).obj x) ((Q.comp I).obj x)
  naturality : ∀ (I : SmallCat) {x y : (X.cat I).Obj} (f : (X.cat I).Hom x y),
    (W.cat I).comp ((Q.comp I).map f) (app I x) =
      (W.cat I).comp (app I y) ((P.comp I).map f)
  ps_compat : ∀ {I K : SmallCat} (u : CatFunctor I K) (x : (X.cat K).Obj),
    (W.cat I).comp (app I ((X.pb u).obj x)) (P.psIso u x).hom =
      (W.cat I).comp (Q.psIso u x).hom ((W.pb u).map (app K x))

def internalHomCat (X : SmallPrederivator) (W : LargePrederivator) : LargeCat where
  Obj := PsdNat X W
  Hom := Modification
  id := fun P =>
    { app := fun I x => (W.cat I).id ((P.comp I).obj x)
      naturality := fun I {_ _} f => by rw [(W.cat I).comp_id, (W.cat I).id_comp]
      ps_compat := fun u x => by rw [(W.pb u).map_id, (W.cat _).id_comp, (W.cat _).comp_id] }
  comp := fun β α =>
    { app := fun I x => (W.cat I).comp (β.app I x) (α.app I x)
      naturality := fun I {_ _} f => by
        rw [← (W.cat I).comp_assoc, β.naturality, (W.cat I).comp_assoc, α.naturality,
            ← (W.cat I).comp_assoc]
      ps_compat := fun u x => by
        rw [(W.pb u).map_comp, (W.cat _).comp_assoc, α.ps_compat,
            ← (W.cat _).comp_assoc, β.ps_compat, (W.cat _).comp_assoc] }
  id_comp := fun α => by
    cases α; congr 1; funext I x; exact (W.cat I).id_comp _
  comp_id := fun α => by
    cases α; congr 1; funext I x; exact (W.cat I).comp_id _
  comp_assoc := fun γ β α => by
    cases γ; cases β; cases α; congr 1; funext I x; exact (W.cat I).comp_assoc _ _ _

/-! ### 5. Canonical Set-Valued Monoidal Prederivator `vSetLargePrederiv` -/

structure SetDiagram (I : SmallCat) : Type 1 where
  obj : I.Obj → Type
  map : ∀ {a b : I.Obj}, I.Hom a b → obj a → obj b
  map_id : ∀ (a : I.Obj) (x : obj a), map (I.id a) x = x
  map_comp : ∀ {a b c : I.Obj} (g : I.Hom b c) (f : I.Hom a b) (x : obj a),
    map (I.comp g f) x = map g (map f x)

structure SetDiagramHom {I : SmallCat} (F G : SetDiagram I) : Type 1 where
  app : ∀ a : I.Obj, F.obj a → G.obj a
  naturality : ∀ {a b : I.Obj} (f : I.Hom a b) (x : F.obj a),
    G.map f (app a x) = app b (F.map f x)

abbrev vSetLargeCat (I : SmallCat) : LargeCat where
  Obj := SetDiagram I
  Hom := SetDiagramHom
  id := fun F => { app := fun _ x => x, naturality := fun _ _ => rfl }
  comp := fun β α =>
    { app := fun a x => β.app a (α.app a x)
      naturality := fun f x => by rw [β.naturality, α.naturality] }
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

def vSetMon (I : SmallCat) : MonStructureOn (vSetLargeCat I) where
  tensorObj := fun F G =>
    { obj := fun a => F.obj a × G.obj a
      map := fun f p => (F.map f p.1, G.map f p.2)
      map_id := fun a p => Prod.ext (F.map_id a p.1) (G.map_id a p.2)
      map_comp := fun g f p => Prod.ext (F.map_comp g f p.1) (G.map_comp g f p.2) }
  tensorHom := fun α β =>
    { app := fun a p => (α.app a p.1, β.app a p.2)
      naturality := fun f p => Prod.ext (α.naturality f p.1) (β.naturality f p.2) }
  tensor_id := fun _ _ => rfl
  tensor_comp := fun _ _ _ _ => rfl
  unitObj :=
    { obj := fun _ => PUnit
      map := fun _ _ => PUnit.unit
      map_id := fun _ _ => rfl
      map_comp := fun _ _ _ => rfl }
  assoc := fun _ _ _ =>
    { hom := { app := fun _ p => (p.1.1, (p.1.2, p.2)), naturality := fun _ _ => rfl }
      inv := { app := fun _ p => ((p.1, p.2.1), p.2.2), naturality := fun _ _ => rfl }
      hom_inv := rfl
      inv_hom := rfl }
  assoc_nat := fun _ _ _ => rfl
  leftUnitor := fun _ =>
    { hom := { app := fun _ p => p.2, naturality := fun _ _ => rfl }
      inv := { app := fun _ x => (PUnit.unit, x), naturality := fun _ _ => rfl }
      hom_inv := rfl
      inv_hom := rfl }
  leftUnitor_nat := fun _ => rfl
  rightUnitor := fun _ =>
    { hom := { app := fun _ p => p.1, naturality := fun _ _ => rfl }
      inv := { app := fun _ x => (x, PUnit.unit), naturality := fun _ _ => rfl }
      hom_inv := rfl
      inv_hom := rfl }
  rightUnitor_nat := fun _ => rfl
  pentagon := fun _ _ _ _ => rfl
  triangle := fun _ _ => rfl

def vSetLargePrederiv : LargePrederivator where
  cat := vSetLargeCat
  pb := fun u =>
    { obj := fun F =>
        { obj := fun a => F.obj (u.obj a)
          map := fun f x => F.map (u.map f) x
          map_id := fun a x => by rw [u.map_id, F.map_id]
          map_comp := fun g f x => by rw [u.map_comp, F.map_comp] }
      map := fun α =>
        { app := fun a x => α.app (u.obj a) x
          naturality := fun f x => α.naturality (u.map f) x }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  pb_id_obj := fun _ _ => rfl
  pb_id_map := fun {_} {_ _} _ => rfl
  pb_comp_obj := fun _ _ _ => rfl
  pb_comp_map := fun {_ _ _} _ _ {_ _} _ => rfl
  pb2 := fun α F =>
    { app := fun a x => F.map (α.app a) x
      naturality := fun f x => by
        rw [← F.map_comp, α.naturality, F.map_comp] }
  pb2_nat := fun {_ _} {_ _} α {_ _} β => by
    dsimp only [vSetLargeCat]; congr 1; funext a x; exact (β.naturality (α.app a) x).symm
  pb2_id := fun u F => by
    congr 1; funext a x; exact F.map_id (u.obj a) x
  pb2_vcomp := fun β α F => by
    congr 1; funext a x; exact F.map_comp (β.app a) (α.app a) x
  pb2_whiskerL := fun {_ _ _} _ {_ _} _ _ => rfl
  pb2_whiskerR := fun {_ _ _} {_ _} _ _ _ => rfl

def internalHomVSetPbObj {X : SmallPrederivator} {J₁ J₂ : SmallCat}
    (v : CatFunctor J₁ J₂) (P : PsdNat X (shiftPrederiv vSetLargePrederiv J₂)) :
    PsdNat X (shiftPrederiv vSetLargePrederiv J₁) where
  comp := fun I =>
    { obj := fun x =>
        (vSetLargePrederiv.pb (prodFunctor (CatFunctor.id I) v)).obj ((P.comp I).obj x)
      map := fun f =>
        (vSetLargePrederiv.pb (prodFunctor (CatFunctor.id I) v)).map ((P.comp I).map f)
      map_id := fun x => by rw [(P.comp I).map_id]; rfl
      map_comp := fun g f => by rw [(P.comp I).map_comp]; rfl }
  psIso := fun {I K} u x =>
    { hom := (vSetLargePrederiv.pb (prodFunctor (CatFunctor.id I) v)).map (P.psIso u x).hom
      inv := (vSetLargePrederiv.pb (prodFunctor (CatFunctor.id I) v)).map (P.psIso u x).inv
      hom_inv := by
        have h := (P.psIso u x).hom_inv
        dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at h ⊢
        congr 1; funext ij p
        exact congrArg (fun m => m.app (ij.1, v.obj ij.2) p) h
      inv_hom := by
        have h := (P.psIso u x).inv_hom
        dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at h ⊢
        congr 1; funext ij p
        exact congrArg (fun m => m.app (ij.1, v.obj ij.2) p) h }
  psIso_nat := fun {I K} u {x y} f => by
    have h := P.psIso_nat u f
    dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at h ⊢
    congr 1; funext ij p
    exact congrArg (fun m => m.app (ij.1, v.obj ij.2) p) h
  psIso_id := fun I x => by
    have h := P.psIso_id I x
    dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat, LargeCat.eqToHom] at h ⊢
    congr 1; funext ij p
    exact congrArg (fun m => m.app (ij.1, v.obj ij.2) p) h
  psIso_comp := fun {I K L} w u x => by
    have h := P.psIso_comp w u x
    dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat, LargeCat.eqToHom] at h ⊢
    congr 1; funext ij p
    exact congrArg (fun m => m.app (ij.1, v.obj ij.2) p) h
  psIso_2cell := fun {I K} {w₁ w₂} α x => by
    have h := P.psIso_2cell α x
    have hmk : ∀ {F G : SetDiagram (prodCat I J₁)} {m₁ m₂ : SetDiagramHom F G},
        (∀ ij p, m₁.app ij p = m₂.app ij p) → m₁ = m₂ := by
      intro _ _ m₁ m₂ hm; cases m₁; cases m₂; congr 1; funext ij p; exact hm ij p
    apply hmk; intro ij p
    have h1 := congrArg (fun m => m.app (ij.1, v.obj ij.2) p) h
    dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat, prodNatTrans,
      CatNatTrans.id, prodFunctor, CatFunctor.id] at h1 ⊢
    rw [v.map_id ij.2]
    exact h1

def internalHomVSetPbMap {X : SmallPrederivator} {J₁ J₂ : SmallCat}
    (v : CatFunctor J₁ J₂) {P Q : PsdNat X (shiftPrederiv vSetLargePrederiv J₂)}
    (θ : Modification P Q) :
    Modification (internalHomVSetPbObj v P) (internalHomVSetPbObj v Q) where
  app := fun I x =>
    (vSetLargePrederiv.pb (prodFunctor (CatFunctor.id I) v)).map (θ.app I x)
  naturality := fun I {_ _} f => by
    have h := θ.naturality I f
    dsimp only [internalHomVSetPbObj, shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at h ⊢
    congr 1; funext ij p
    exact congrArg (fun m => m.app (ij.1, v.obj ij.2) p) h
  ps_compat := fun {I K} u x => by
    have h := θ.ps_compat u x
    dsimp only [internalHomVSetPbObj, shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at h ⊢
    congr 1; funext ij p
    exact congrArg (fun m => m.app (ij.1, v.obj ij.2) p) h

def internalHomVSetPb2 {X : SmallPrederivator} {J₁ J₂ : SmallCat}
    {u v : CatFunctor J₁ J₂} (α : CatNatTrans u v)
    (P : PsdNat X (shiftPrederiv vSetLargePrederiv J₂)) :
    Modification (internalHomVSetPbObj u P) (internalHomVSetPbObj v P) where
  app := fun I x =>
    vSetLargePrederiv.pb2 (prodNatTrans (CatNatTrans.id (CatFunctor.id I)) α) ((P.comp I).obj x)
  naturality := fun I {x y} f => by
    dsimp only [internalHomVSetPbObj, shiftPrederiv, vSetLargePrederiv, vSetLargeCat]
    congr 1; funext ij p
    exact (((P.comp I).map f).naturality (a := (ij.1, u.obj ij.2)) (b := (ij.1, v.obj ij.2))
      (I.id ij.1, α.app ij.2) p).symm
  ps_compat := fun {I K} w x => by
    dsimp only [internalHomVSetPbObj, shiftPrederiv, vSetLargePrederiv, vSetLargeCat,
      prodNatTrans, CatNatTrans.id]
    congr 1; funext ij p
    have hn := (P.psIso w x).hom.naturality (a := (ij.1, u.obj ij.2)) (b := (ij.1, v.obj ij.2))
      (I.id ij.1, α.app ij.2) p
    dsimp only [shiftPrederiv, vSetLargePrederiv] at hn
    rw [w.map_id ij.1] at hn
    exact hn

def internalHomVSetPrederiv (X : SmallPrederivator) : LargePrederivator where
  cat := fun J => internalHomCat X (shiftPrederiv vSetLargePrederiv J)
  pb := fun {J₁ J₂} v =>
    { obj := internalHomVSetPbObj v
      map := internalHomVSetPbMap v
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  pb_id_obj := fun _ _ => rfl
  pb_id_map := fun {_} {_ _} _ => rfl
  pb_comp_obj := fun _ _ _ => rfl
  pb_comp_map := fun {_ _ _} _ _ {_ _} _ => rfl
  pb2 := internalHomVSetPb2
  pb2_nat := fun {_ _} {u v} α {_ _} θ => by
    dsimp only [internalHomCat, internalHomVSetPbObj, internalHomVSetPbMap, internalHomVSetPb2,
      shiftPrederiv, vSetLargePrederiv, vSetLargeCat]
    congr 1; funext I x; congr 1; funext ij p
    exact ((θ.app I x).naturality (a := (ij.1, u.obj ij.2)) (b := (ij.1, v.obj ij.2))
      (I.id ij.1, α.app ij.2) p).symm
  pb2_id := fun u P => by
    dsimp only [internalHomCat, internalHomVSetPbObj, internalHomVSetPb2,
      shiftPrederiv, vSetLargePrederiv, vSetLargeCat]
    congr 1; funext I x; congr 1; funext ij p
    exact ((P.comp I).obj x).map_id (ij.1, u.obj ij.2) p
  pb2_vcomp := fun {J₁ J₂} {u v w} β α P => by
    dsimp only [internalHomCat, internalHomVSetPbObj, internalHomVSetPb2,
      shiftPrederiv, vSetLargePrederiv, vSetLargeCat]
    congr 1; funext I x; congr 1; funext ij p
    dsimp only [prodNatTrans, CatNatTrans.id, CatNatTrans.vcomp]
    have hc := ((P.comp I).obj x).map_comp
      (a := (ij.1, u.obj ij.2)) (b := (ij.1, v.obj ij.2)) (c := (ij.1, w.obj ij.2))
      (I.id ij.1, β.app ij.2) (I.id ij.1, α.app ij.2) p
    dsimp only [prodCat] at hc
    rw [I.id_comp] at hc
    exact hc
  pb2_whiskerL := fun {_ _ _} _ {_ _} _ _ => rfl
  pb2_whiskerR := fun {_ _ _} {_ _} _ _ _ => rfl

/-! ### 6. External Product `P ⊠ Q`, Precomposition `R ∘ ⊕`, Yoneda Morphism, and Ends -/

def prodSmallPrederiv (X Y : SmallPrederivator) : SmallPrederivator where
  cat := fun I => prodCat (X.cat I) (Y.cat I)
  pb := fun u => prodFunctor (X.pb u) (Y.pb u)
  pb_id_obj := fun I a => Prod.ext (X.pb_id_obj I a.1) (Y.pb_id_obj I a.2)
  pb_id_map := fun {I} {a b} f => by
    have hEq : ∀ {a₁ b₁ : (X.cat I).Obj} {a₂ b₂ : (Y.cat I).Obj}
        (e₁ : a₁ = b₁) (e₂ : a₂ = b₂),
        SmallCat.eqToHom (C := prodCat (X.cat I) (Y.cat I))
          (Prod.ext (x := (a₁, a₂)) (y := (b₁, b₂)) e₁ e₂) =
          (SmallCat.eqToHom e₁, SmallCat.eqToHom e₂) := by
      intro _ _ _ _ e₁ e₂; cases e₁; cases e₂; rfl
    have hEqS : ∀ {a₁ b₁ : (X.cat I).Obj} {a₂ b₂ : (Y.cat I).Obj}
        (e₁ : a₁ = b₁) (e₂ : a₂ = b₂),
        SmallCat.eqToHom (C := prodCat (X.cat I) (Y.cat I))
          (Prod.ext (x := (a₁, a₂)) (y := (b₁, b₂)) e₁ e₂).symm =
          (SmallCat.eqToHom e₁.symm, SmallCat.eqToHom e₂.symm) := by
      intro _ _ _ _ e₁ e₂; cases e₁; cases e₂; rfl
    rcases a with ⟨a₁, a₂⟩; rcases b with ⟨b₁, b₂⟩
    dsimp only [prodFunctor, prodCat]
    rw [hEq (X.pb_id_obj I a₁) (Y.pb_id_obj I a₂),
        hEqS (X.pb_id_obj I b₁) (Y.pb_id_obj I b₂)]
    exact Prod.ext (X.pb_id_map f.1) (Y.pb_id_map f.2)
  pb_comp_obj := fun v u a => Prod.ext (X.pb_comp_obj v u a.1) (Y.pb_comp_obj v u a.2)
  pb_comp_map := fun {I K L} v u {a b} f => by
    have hEq : ∀ {a₁ b₁ : (X.cat I).Obj} {a₂ b₂ : (Y.cat I).Obj}
        (e₁ : a₁ = b₁) (e₂ : a₂ = b₂),
        SmallCat.eqToHom (C := prodCat (X.cat I) (Y.cat I))
          (Prod.ext (x := (a₁, a₂)) (y := (b₁, b₂)) e₁ e₂) =
          (SmallCat.eqToHom e₁, SmallCat.eqToHom e₂) := by
      intro _ _ _ _ e₁ e₂; cases e₁; cases e₂; rfl
    have hEqS : ∀ {a₁ b₁ : (X.cat I).Obj} {a₂ b₂ : (Y.cat I).Obj}
        (e₁ : a₁ = b₁) (e₂ : a₂ = b₂),
        SmallCat.eqToHom (C := prodCat (X.cat I) (Y.cat I))
          (Prod.ext (x := (a₁, a₂)) (y := (b₁, b₂)) e₁ e₂).symm =
          (SmallCat.eqToHom e₁.symm, SmallCat.eqToHom e₂.symm) := by
      intro _ _ _ _ e₁ e₂; cases e₁; cases e₂; rfl
    rcases a with ⟨a₁, a₂⟩; rcases b with ⟨b₁, b₂⟩
    dsimp only [prodFunctor, prodCat]
    rw [hEq (X.pb_comp_obj v u a₁) (Y.pb_comp_obj v u a₂),
        hEqS (X.pb_comp_obj v u b₁) (Y.pb_comp_obj v u b₂)]
    exact Prod.ext (X.pb_comp_map v u f.1) (Y.pb_comp_map v u f.2)
  pb2 := fun α => prodNatTrans (X.pb2 α) (Y.pb2 α)
  pb2_id := fun u a => Prod.ext (X.pb2_id u a.1) (Y.pb2_id u a.2)
  pb2_vcomp := fun β α a => Prod.ext (X.pb2_vcomp β α a.1) (Y.pb2_vcomp β α a.2)
  pb2_whiskerL := fun {I J K} v {u₁ u₂} α a => by
    have hEq : ∀ {a₁ b₁ : (X.cat I).Obj} {a₂ b₂ : (Y.cat I).Obj}
        (e₁ : a₁ = b₁) (e₂ : a₂ = b₂),
        SmallCat.eqToHom (C := prodCat (X.cat I) (Y.cat I))
          (Prod.ext (x := (a₁, a₂)) (y := (b₁, b₂)) e₁ e₂) =
          (SmallCat.eqToHom e₁, SmallCat.eqToHom e₂) := by
      intro _ _ _ _ e₁ e₂; cases e₁; cases e₂; rfl
    have hEqS : ∀ {a₁ b₁ : (X.cat I).Obj} {a₂ b₂ : (Y.cat I).Obj}
        (e₁ : a₁ = b₁) (e₂ : a₂ = b₂),
        SmallCat.eqToHom (C := prodCat (X.cat I) (Y.cat I))
          (Prod.ext (x := (a₁, a₂)) (y := (b₁, b₂)) e₁ e₂).symm =
          (SmallCat.eqToHom e₁.symm, SmallCat.eqToHom e₂.symm) := by
      intro _ _ _ _ e₁ e₂; cases e₁; cases e₂; rfl
    rcases a with ⟨a₁, a₂⟩
    dsimp only [prodNatTrans, prodFunctor, prodCat]
    rw [hEq (X.pb_comp_obj v u₁ a₁) (Y.pb_comp_obj v u₁ a₂),
        hEqS (X.pb_comp_obj v u₂ a₁) (Y.pb_comp_obj v u₂ a₂)]
    exact Prod.ext (X.pb2_whiskerL v α a₁) (Y.pb2_whiskerL v α a₂)
  pb2_whiskerR := fun {I J K} {v₁ v₂} α u a => by
    have hEq : ∀ {a₁ b₁ : (X.cat I).Obj} {a₂ b₂ : (Y.cat I).Obj}
        (e₁ : a₁ = b₁) (e₂ : a₂ = b₂),
        SmallCat.eqToHom (C := prodCat (X.cat I) (Y.cat I))
          (Prod.ext (x := (a₁, a₂)) (y := (b₁, b₂)) e₁ e₂) =
          (SmallCat.eqToHom e₁, SmallCat.eqToHom e₂) := by
      intro _ _ _ _ e₁ e₂; cases e₁; cases e₂; rfl
    have hEqS : ∀ {a₁ b₁ : (X.cat I).Obj} {a₂ b₂ : (Y.cat I).Obj}
        (e₁ : a₁ = b₁) (e₂ : a₂ = b₂),
        SmallCat.eqToHom (C := prodCat (X.cat I) (Y.cat I))
          (Prod.ext (x := (a₁, a₂)) (y := (b₁, b₂)) e₁ e₂).symm =
          (SmallCat.eqToHom e₁.symm, SmallCat.eqToHom e₂.symm) := by
      intro _ _ _ _ e₁ e₂; cases e₁; cases e₂; rfl
    rcases a with ⟨a₁, a₂⟩
    dsimp only [prodNatTrans, prodFunctor, prodCat]
    rw [hEq (X.pb_comp_obj v₁ u a₁) (Y.pb_comp_obj v₁ u a₂),
        hEqS (X.pb_comp_obj v₂ u a₁) (Y.pb_comp_obj v₂ u a₂)]
    exact Prod.ext (X.pb2_whiskerR α u a₁) (Y.pb2_whiskerR α u a₂)

def extProd (X : SmallMonPrederivator) (J : SmallCat)
    (P Q : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J)) :
    PsdNat (prodSmallPrederiv X.toSmallPrederivator X.toSmallPrederivator)
      (shiftPrederiv vSetLargePrederiv J) where
  comp := fun I =>
    { obj := fun xy => (vSetMon (prodCat I J)).tensorObj ((P.comp I).obj xy.1) ((Q.comp I).obj xy.2)
      map := fun fg => (vSetMon (prodCat I J)).tensorHom ((P.comp I).map fg.1) ((Q.comp I).map fg.2)
      map_id := fun xy => by
        dsimp only [prodSmallPrederiv, prodCat]
        rw [(P.comp I).map_id, (Q.comp I).map_id]; rfl
      map_comp := fun g f => by
        dsimp only [prodSmallPrederiv, prodCat]
        rw [(P.comp I).map_comp, (Q.comp I).map_comp]; rfl }
  psIso := fun u xy =>
    { hom := (vSetMon (prodCat _ J)).tensorHom (P.psIso u xy.1).hom (Q.psIso u xy.2).hom
      inv := (vSetMon (prodCat _ J)).tensorHom (P.psIso u xy.1).inv (Q.psIso u xy.2).inv
      hom_inv := by
        have hp := (P.psIso u xy.1).hom_inv
        have hq := (Q.psIso u xy.2).hom_inv
        dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat, vSetMon] at hp hq ⊢
        congr 1; funext a p
        exact Prod.ext (congrArg (fun m => m.app a p.1) hp) (congrArg (fun m => m.app a p.2) hq)
      inv_hom := by
        have hp := (P.psIso u xy.1).inv_hom
        have hq := (Q.psIso u xy.2).inv_hom
        dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat, vSetMon] at hp hq ⊢
        congr 1; funext a p
        exact Prod.ext (congrArg (fun m => m.app a p.1) hp) (congrArg (fun m => m.app a p.2) hq) }
  psIso_nat := fun {_ _} u {_ _} fg => by
    have hp := P.psIso_nat u fg.1
    have hq := Q.psIso_nat u fg.2
    dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat, vSetMon] at hp hq ⊢
    congr 1; funext a p
    exact Prod.ext (congrArg (fun m => m.app a p.1) hp) (congrArg (fun m => m.app a p.2) hq)
  psIso_id := fun I xy => by
    have hEq : ∀ {a₁ b₁ a₂ b₂ : (X.mcat I).Obj} (e₁ : a₁ = b₁) (e₂ : a₂ = b₂),
        SmallCat.eqToHom (C := prodCat (X.mcat I).toSmallCat (X.mcat I).toSmallCat)
          (Prod.ext (x := (a₁, a₂)) (y := (b₁, b₂)) e₁ e₂) =
          (SmallCat.eqToHom e₁, SmallCat.eqToHom e₂) := by
      intro _ _ _ _ e₁ e₂; cases e₁; cases e₂; rfl
    rcases xy with ⟨x, y⟩
    have hp := P.psIso_id I x
    have hq := Q.psIso_id I y
    dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat, vSetMon, prodSmallPrederiv,
      LargeCat.eqToHom] at hp hq ⊢
    congr 1; funext a p
    rw [hEq (X.pb_id_obj I x) (X.pb_id_obj I y)]
    exact Prod.ext (congrArg (fun m => m.app a p.1) hp) (congrArg (fun m => m.app a p.2) hq)
  psIso_comp := fun {I K L} v u xy => by
    have hEq : ∀ {a₁ b₁ a₂ b₂ : (X.mcat I).Obj} (e₁ : a₁ = b₁) (e₂ : a₂ = b₂),
        SmallCat.eqToHom (C := prodCat (X.mcat I).toSmallCat (X.mcat I).toSmallCat)
          (Prod.ext (x := (a₁, a₂)) (y := (b₁, b₂)) e₁ e₂) =
          (SmallCat.eqToHom e₁, SmallCat.eqToHom e₂) := by
      intro _ _ _ _ e₁ e₂; cases e₁; cases e₂; rfl
    rcases xy with ⟨x, y⟩
    have hp := P.psIso_comp v u x
    have hq := Q.psIso_comp v u y
    dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat, vSetMon, prodSmallPrederiv,
      LargeCat.eqToHom] at hp hq ⊢
    congr 1; funext a p
    rw [hEq (X.pb_comp_obj v u x) (X.pb_comp_obj v u y)]
    exact Prod.ext (congrArg (fun m => m.app a p.1) hp) (congrArg (fun m => m.app a p.2) hq)
  psIso_2cell := fun {_ _} {_ _} α xy => by
    have hp := P.psIso_2cell α xy.1
    have hq := Q.psIso_2cell α xy.2
    dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat, vSetMon] at hp hq ⊢
    congr 1; funext a p
    exact Prod.ext (congrArg (fun m => m.app a p.1) hp) (congrArg (fun m => m.app a p.2) hq)

def precompTensor (X : SmallMonPrederivator) (J : SmallCat)
    (R : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J)) :
    PsdNat (prodSmallPrederiv X.toSmallPrederivator X.toSmallPrederivator)
      (shiftPrederiv vSetLargePrederiv J) where
  comp := fun I =>
    { obj := fun xy => (R.comp I).obj ((X.mcat I).tensorObj xy.1 xy.2)
      map := fun fg => (R.comp I).map ((X.mcat I).tensorHom fg.1 fg.2)
      map_id := fun xy => by
        dsimp only [prodSmallPrederiv]
        rw [(X.mcat I).tensor_id, (R.comp I).map_id]
      map_comp := fun g f => by
        dsimp only [prodSmallPrederiv]
        rw [(X.mcat I).tensor_comp, (R.comp I).map_comp] }
  psIso := fun {I K} u xy =>
    { hom := (vSetLargeCat (prodCat I J)).comp
        ((R.comp I).map (SmallCat.eqToHom (X.pb_tensor_obj u xy.1 xy.2)))
        (R.psIso u ((X.mcat K).tensorObj xy.1 xy.2)).hom
      inv := (vSetLargeCat (prodCat I J)).comp
        (R.psIso u ((X.mcat K).tensorObj xy.1 xy.2)).inv
        ((R.comp I).map (SmallCat.eqToHom (X.pb_tensor_obj u xy.1 xy.2).symm))
      hom_inv := by
        have hEqId : ∀ {a b : (X.mcat I).Obj} (e : a = b),
            (X.mcat I).comp (SmallCat.eqToHom e.symm) (SmallCat.eqToHom e) = (X.mcat I).id a := by
          intro _ _ e; cases e; exact (X.mcat I).id_comp _
        have hcomp : ((shiftPrederiv vSetLargePrederiv J).cat I).comp
            ((R.comp I).map (SmallCat.eqToHom (X.pb_tensor_obj u xy.1 xy.2).symm))
            ((R.comp I).map (SmallCat.eqToHom (X.pb_tensor_obj u xy.1 xy.2))) =
            ((shiftPrederiv vSetLargePrederiv J).cat I).id _ := by
          rw [← (R.comp I).map_comp, hEqId, (R.comp I).map_id]
        have hinv := (R.psIso u ((X.mcat K).tensorObj xy.1 xy.2)).hom_inv
        have hmk : ∀ {F G : SetDiagram (prodCat I J)} {m₁ m₂ : SetDiagramHom F G},
            (∀ a p, m₁.app a p = m₂.app a p) → m₁ = m₂ := by
          intro _ _ m₁ m₂ hm; cases m₁; cases m₂; congr 1; funext a p; exact hm a p
        apply hmk; intro a p
        dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at hinv hcomp p ⊢
        have h1 := congrArg (fun m => m.app a ((R.psIso u ((X.mcat K).tensorObj xy.1 xy.2)).hom.app a p)) hcomp
        dsimp only at h1
        exact (congrArg ((R.psIso u ((X.mcat K).tensorObj xy.1 xy.2)).inv.app a) h1).trans
          (congrArg (fun m => m.app a p) hinv)
      inv_hom := by
        have hEqId : ∀ {a b : (X.mcat I).Obj} (e : a = b),
            (X.mcat I).comp (SmallCat.eqToHom e) (SmallCat.eqToHom e.symm) = (X.mcat I).id b := by
          intro _ _ e; cases e; exact (X.mcat I).id_comp _
        have hcomp : ((shiftPrederiv vSetLargePrederiv J).cat I).comp
            ((R.comp I).map (SmallCat.eqToHom (X.pb_tensor_obj u xy.1 xy.2)))
            ((R.comp I).map (SmallCat.eqToHom (X.pb_tensor_obj u xy.1 xy.2).symm)) =
            ((shiftPrederiv vSetLargePrederiv J).cat I).id _ := by
          rw [← (R.comp I).map_comp, hEqId, (R.comp I).map_id]
        have hinv := (R.psIso u ((X.mcat K).tensorObj xy.1 xy.2)).inv_hom
        have hmk : ∀ {F G : SetDiagram (prodCat I J)} {m₁ m₂ : SetDiagramHom F G},
            (∀ a p, m₁.app a p = m₂.app a p) → m₁ = m₂ := by
          intro _ _ m₁ m₂ hm; cases m₁; cases m₂; congr 1; funext a p; exact hm a p
        apply hmk; intro a p
        dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at hinv hcomp p ⊢
        have h1 := congrArg (fun m => m.app a
            (((R.comp I).map (SmallCat.eqToHom (X.pb_tensor_obj u xy.1 xy.2).symm)).app a p)) hinv
        dsimp only at h1
        exact (congrArg (((R.comp I).map (SmallCat.eqToHom (X.pb_tensor_obj u xy.1 xy.2))).app a) h1).trans
          (congrArg (fun m => m.app a p) hcomp) }
  psIso_nat := fun {I K} u {xy₁ xy₂} fg => by
    have hnat := R.psIso_nat u ((X.mcat K).tensorHom fg.1 fg.2)
    have ht := X.pb_tensor_map u fg.1 fg.2
    have hEqId : ∀ {a b : (X.mcat I).Obj} (e : a = b),
        (X.mcat I).comp (SmallCat.eqToHom e) (SmallCat.eqToHom e.symm) = (X.mcat I).id b := by
      intro _ _ e; cases e; exact (X.mcat I).id_comp _
    have hstep : (X.mcat I).comp (SmallCat.eqToHom (X.pb_tensor_obj u xy₂.1 xy₂.2))
        ((X.pb u).map ((X.mcat K).tensorHom fg.1 fg.2)) =
        (X.mcat I).comp ((X.mcat I).tensorHom ((X.pb u).map fg.1) ((X.pb u).map fg.2))
          (SmallCat.eqToHom (X.pb_tensor_obj u xy₁.1 xy₁.2)) := by
      rw [ht, ← (X.mcat I).comp_assoc, hEqId, (X.mcat I).id_comp]
    have hmk : ∀ {F G : SetDiagram (prodCat I J)} {m₁ m₂ : SetDiagramHom F G},
        (∀ a p, m₁.app a p = m₂.app a p) → m₁ = m₂ := by
      intro _ _ m₁ m₂ hm; cases m₁; cases m₂; congr 1; funext a p; exact hm a p
    apply hmk; intro a p
    dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat, prodSmallPrederiv, prodFunctor] at hnat ⊢
    have h1 := congrArg (fun m => m.app a ((R.psIso u ((X.mcat K).tensorObj xy₁.1 xy₁.2)).hom.app a p))
      ((R.comp I).map_comp ((X.mcat I).tensorHom ((X.pb u).map fg.1) ((X.pb u).map fg.2))
        (SmallCat.eqToHom (X.pb_tensor_obj u xy₁.1 xy₁.2)))
    have h2 := congrArg (fun m => m.app a ((R.psIso u ((X.mcat K).tensorObj xy₁.1 xy₁.2)).hom.app a p))
      ((R.comp I).map_comp (SmallCat.eqToHom (X.pb_tensor_obj u xy₂.1 xy₂.2))
        ((X.pb u).map ((X.mcat K).tensorHom fg.1 fg.2)))
    dsimp only [vSetLargePrederiv, vSetLargeCat] at h1 h2
    rw [← h1, ← hstep, h2]
    exact congrArg (fun x => ((R.comp I).map (SmallCat.eqToHom (X.pb_tensor_obj u xy₂.1 xy₂.2))).app a x)
      (congrArg (fun m => m.app a p) hnat)
  psIso_id := fun I xy => by
    rcases xy with ⟨x, y⟩
    have hid := R.psIso_id I ((X.mcat I).tensorObj x y)
    have h1 : ∀ {a₁ b₁ a₂ b₂ : (X.mcat I).Obj} (e₁ : a₁ = b₁) (e₂ : a₂ = b₂),
        SmallCat.eqToHom (C := prodCat (X.mcat I).toSmallCat (X.mcat I).toSmallCat)
          (Prod.ext (x := (a₁, a₂)) (y := (b₁, b₂)) e₁ e₂) =
          (SmallCat.eqToHom e₁, SmallCat.eqToHom e₂) := by
      intro _ _ _ _ e₁ e₂; cases e₁; cases e₂; rfl
    have hEq : ∀ {x' y' xy' : (X.mcat I).Obj}
        (e₁ : x' = x) (e₂ : y' = y) (et : xy' = (X.mcat I).tensorObj x' y')
        (eid : xy' = (X.mcat I).tensorObj x y),
        (X.mcat I).comp ((X.mcat I).tensorHom (SmallCat.eqToHom e₁) (SmallCat.eqToHom e₂))
          (SmallCat.eqToHom et) = SmallCat.eqToHom eid := by
      intro _ _ _ e₁ e₂ et eid; cases e₁; cases e₂; cases et; cases eid
      dsimp only [SmallCat.eqToHom]; rw [(X.mcat I).tensor_id, (X.mcat I).id_comp]
    have hmk : ∀ {F G : SetDiagram (prodCat I J)} {m₁ m₂ : SetDiagramHom F G},
        (∀ a p, m₁.app a p = m₂.app a p) → m₁ = m₂ := by
      intro _ _ m₁ m₂ hm; cases m₁; cases m₂; congr 1; funext a p; exact hm a p
    apply hmk; intro a p
    dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat, prodSmallPrederiv,
      LargeCat.eqToHom] at hid ⊢
    rw [h1 (X.pb_id_obj I x) (X.pb_id_obj I y)]
    have hmc := congrArg (fun m => m.app a ((R.psIso (CatFunctor.id I) ((X.mcat I).tensorObj x y)).hom.app a p))
      ((R.comp I).map_comp
        ((X.mcat I).tensorHom (SmallCat.eqToHom (X.pb_id_obj I x))
          (SmallCat.eqToHom (X.pb_id_obj I y)))
        (SmallCat.eqToHom (X.pb_tensor_obj (CatFunctor.id I) x y)))
    dsimp only [vSetLargePrederiv, vSetLargeCat] at hmc
    rw [← hmc, hEq (X.pb_id_obj I x) (X.pb_id_obj I y)
        (X.pb_tensor_obj (CatFunctor.id I) x y) (X.pb_id_obj I ((X.mcat I).tensorObj x y))]
    exact congrArg (fun m => m.app a p) hid
  psIso_comp := fun {I K L} v u xy => by
    rcases xy with ⟨x, y⟩
    have hcomp := R.psIso_comp v u ((X.mcat L).tensorObj x y)
    have hnat := R.psIso_nat u (SmallCat.eqToHom (X.pb_tensor_obj v x y))
    have h1 : ∀ {a₁ b₁ a₂ b₂ : (X.mcat I).Obj} (e₁ : a₁ = b₁) (e₂ : a₂ = b₂),
        SmallCat.eqToHom (C := prodCat (X.mcat I).toSmallCat (X.mcat I).toSmallCat)
          (Prod.ext (x := (a₁, a₂)) (y := (b₁, b₂)) e₁ e₂) =
          (SmallCat.eqToHom e₁, SmallCat.eqToHom e₂) := by
      intro _ _ _ _ e₁ e₂; cases e₁; cases e₂; rfl
    have hEq : ∀ {a₁ b₁ a₂ b₂ : (X.mcat I).Obj} {c₁ c₂ : (X.mcat K).Obj} {d : (X.mcat I).Obj}
        (e₁ : a₁ = b₁) (e₂ : a₂ = b₂)
        (e₃ : c₁ = c₂) (e₄ : (X.pb u).obj c₂ = (X.mcat I).tensorObj b₁ b₂)
        (e₅ : d = (X.pb u).obj c₁) (e₆ : d = (X.mcat I).tensorObj a₁ a₂),
        (X.mcat I).comp ((X.mcat I).tensorHom (SmallCat.eqToHom e₁) (SmallCat.eqToHom e₂))
          (SmallCat.eqToHom e₆) =
        (X.mcat I).comp (SmallCat.eqToHom e₄)
          ((X.mcat I).comp ((X.pb u).map (SmallCat.eqToHom e₃)) (SmallCat.eqToHom e₅)) := by
      intro _ _ _ _ _ _ _ e₁ e₂ e₃ e₄ e₅ e₆
      cases e₁; cases e₂; cases e₃; cases e₅
      dsimp only [SmallCat.eqToHom]
      rw [(X.mcat I).tensor_id, (X.mcat I).id_comp, (X.pb u).map_id, (X.mcat I).comp_id, (X.mcat I).comp_id]
    have hmk : ∀ {F G : SetDiagram (prodCat I J)} {m₁ m₂ : SetDiagramHom F G},
        (∀ a p, m₁.app a p = m₂.app a p) → m₁ = m₂ := by
      intro _ _ m₁ m₂ hm; cases m₁; cases m₂; congr 1; funext a p; exact hm a p
    apply hmk; intro a p
    dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat, prodSmallPrederiv,
      LargeCat.eqToHom] at hcomp hnat ⊢
    rw [h1 (X.pb_comp_obj v u x) (X.pb_comp_obj v u y)]
    have hL := congrArg (fun m => m.app a ((R.psIso (CatFunctor.comp v u) ((X.mcat L).tensorObj x y)).hom.app a p))
      ((R.comp I).map_comp
        ((X.mcat I).tensorHom (SmallCat.eqToHom (X.pb_comp_obj v u x))
          (SmallCat.eqToHom (X.pb_comp_obj v u y)))
        (SmallCat.eqToHom (X.pb_tensor_obj (CatFunctor.comp v u) x y)))
    have hR1 := congrArg (fun m => m.app a ((R.psIso (CatFunctor.comp v u) ((X.mcat L).tensorObj x y)).hom.app a p))
      ((R.comp I).map_comp
        (SmallCat.eqToHom (X.pb_tensor_obj u ((X.pb v).obj x) ((X.pb v).obj y)))
        ((X.mcat I).comp ((X.pb u).map (SmallCat.eqToHom (X.pb_tensor_obj v x y)))
          (SmallCat.eqToHom (X.pb_comp_obj v u ((X.mcat L).tensorObj x y)))))
    have hR2 := congrArg (fun m => m.app a ((R.psIso (CatFunctor.comp v u) ((X.mcat L).tensorObj x y)).hom.app a p))
      ((R.comp I).map_comp
        ((X.pb u).map (SmallCat.eqToHom (X.pb_tensor_obj v x y)))
        (SmallCat.eqToHom (X.pb_comp_obj v u ((X.mcat L).tensorObj x y))))
    dsimp only [vSetLargePrederiv, vSetLargeCat] at hL hR1 hR2
    rw [← hL, hEq (X.pb_comp_obj v u x) (X.pb_comp_obj v u y)
        (X.pb_tensor_obj v x y) (X.pb_tensor_obj u ((X.pb v).obj x) ((X.pb v).obj y))
        (X.pb_comp_obj v u ((X.mcat L).tensorObj x y))
        (X.pb_tensor_obj (CatFunctor.comp v u) x y), hR1, hR2]
    have hc := congrArg (fun m => m.app a p) hcomp
    dsimp only at hc
    rw [hc]
    have hn := congrArg (fun m => m.app a ((R.psIso v ((X.mcat L).tensorObj x y)).hom.app (u.obj a.1, a.2) p)) hnat
    dsimp only at hn
    rw [hn]
  psIso_2cell := fun {I K} {u v} α xy => by
    have h2 := R.psIso_2cell α ((X.mcat K).tensorObj xy.1 xy.2)
    have h2t := X.pb2_tensor α xy.1 xy.2
    have hEqId : ∀ {a b : (X.mcat I).Obj} (e : a = b),
        (X.mcat I).comp (SmallCat.eqToHom e) (SmallCat.eqToHom e.symm) = (X.mcat I).id b := by
      intro _ _ e; cases e; exact (X.mcat I).id_comp _
    have hstep : (X.mcat I).comp (SmallCat.eqToHom (X.pb_tensor_obj v xy.1 xy.2))
        ((X.pb2 α).app ((X.mcat K).tensorObj xy.1 xy.2)) =
        (X.mcat I).comp ((X.mcat I).tensorHom ((X.pb2 α).app xy.1) ((X.pb2 α).app xy.2))
          (SmallCat.eqToHom (X.pb_tensor_obj u xy.1 xy.2)) := by
      rw [h2t, ← (X.mcat I).comp_assoc, hEqId, (X.mcat I).id_comp]
    have hmk : ∀ {F G : SetDiagram (prodCat I J)} {m₁ m₂ : SetDiagramHom F G},
        (∀ a p, m₁.app a p = m₂.app a p) → m₁ = m₂ := by
      intro _ _ m₁ m₂ hm; cases m₁; cases m₂; congr 1; funext a p; exact hm a p
    apply hmk; intro a p
    dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat, prodSmallPrederiv, prodNatTrans] at h2 ⊢
    have hL := congrArg (fun m => m.app a ((R.psIso u ((X.mcat K).tensorObj xy.1 xy.2)).hom.app a p))
      ((R.comp I).map_comp ((X.mcat I).tensorHom ((X.pb2 α).app xy.1) ((X.pb2 α).app xy.2))
        (SmallCat.eqToHom (X.pb_tensor_obj u xy.1 xy.2)))
    have hR := congrArg (fun m => m.app a ((R.psIso u ((X.mcat K).tensorObj xy.1 xy.2)).hom.app a p))
      ((R.comp I).map_comp (SmallCat.eqToHom (X.pb_tensor_obj v xy.1 xy.2))
        ((X.pb2 α).app ((X.mcat K).tensorObj xy.1 xy.2)))
    dsimp only [vSetLargePrederiv, vSetLargeCat] at hL hR
    rw [← hL, ← hstep, hR]
    exact congrArg (fun x => ((R.comp I).map (SmallCat.eqToHom (X.pb_tensor_obj v xy.1 xy.2))).app a x)
      (congrArg (fun m => m.app a p) h2)

def pbPointIso (X : SmallMonPrederivator) {I K : SmallCat} (u : CatFunctor I K)
    (i : I.Obj) (x : (X.mcat K).Obj) :
    @SmallIso (X.mcat unitCat).toSmallCat
      ((X.pb (pointFunctor (u.obj i))).obj x)
      ((X.pb (pointFunctor i)).obj ((X.pb u).obj x)) :=
  have hc : CatFunctor.comp u (pointFunctor i) = pointFunctor (u.obj i) := by
    cases u with
    | mk obj map map_id map_comp =>
      dsimp only [CatFunctor.comp, pointFunctor]
      congr 1; funext a b f; exact map_id i
  have heq : (X.pb (pointFunctor (u.obj i))).obj x = (X.pb (pointFunctor i)).obj ((X.pb u).obj x) := by
    rw [← hc]; exact X.pb_comp_obj u (pointFunctor i) x
  { hom := SmallCat.eqToHom heq
    inv := SmallCat.eqToHom heq.symm
    hom_inv := by
      have h : ∀ {a b : (X.mcat unitCat).Obj} (e : a = b),
          (X.mcat unitCat).comp (SmallCat.eqToHom e.symm) (SmallCat.eqToHom e) =
            (X.mcat unitCat).id a := by
        intro _ _ e; cases e; exact (X.mcat unitCat).id_comp _
      exact h heq
    inv_hom := by
      have h : ∀ {a b : (X.mcat unitCat).Obj} (e : a = b),
          (X.mcat unitCat).comp (SmallCat.eqToHom e) (SmallCat.eqToHom e.symm) =
            (X.mcat unitCat).id b := by
        intro _ _ e; cases e; exact (X.mcat unitCat).id_comp _
      exact h heq }

def yonedaComp (X : SmallMonPrederivator) (J : SmallCat) (a : (X.mcat J.op).Obj)
    (I : SmallCat) :
    SmallToLargeFunctor (X.toSmallPrederivator.cat I)
      ((shiftPrederiv vSetLargePrederiv J).cat I) where
  obj := fun x =>
    { obj := fun ij =>
        (X.mcat unitCat).Hom
          ((X.pb (pointFunctor (I := J.op) ij.2)).obj a)
          ((X.pb (pointFunctor ij.1)).obj x)
      map := fun fg h =>
        (X.mcat unitCat).comp ((X.pb2 (pointNatTrans fg.1)).app x)
          ((X.mcat unitCat).comp h
            ((X.pb2 (pointNatTrans (I := J.op) fg.2)).app a))
      map_id := fun ij h => by
        rcases ij with ⟨i, j⟩
        have hi : pointNatTrans (I.id i) = CatNatTrans.id (pointFunctor i) := rfl
        have hj : pointNatTrans (I := J.op) (J.id j) =
            CatNatTrans.id (pointFunctor (I := J.op) j) := rfl
        dsimp only
        rw [hi, hj, X.pb2_id, X.pb2_id, (X.mcat unitCat).comp_id, (X.mcat unitCat).id_comp]
      map_comp := fun {ij₁ ij₂ ij₃} g f h => by
        rcases ij₁ with ⟨i₁, j₁⟩; rcases ij₂ with ⟨i₂, j₂⟩; rcases ij₃ with ⟨i₃, j₃⟩
        rcases g with ⟨g₁, g₂⟩; rcases f with ⟨f₁, f₂⟩
        have hi : pointNatTrans (I.comp g₁ f₁) =
            CatNatTrans.vcomp (pointNatTrans g₁) (pointNatTrans f₁) := rfl
        have hj : pointNatTrans (I := J.op) (J.comp g₂ f₂) =
            CatNatTrans.vcomp (pointNatTrans (I := J.op) f₂)
              (pointNatTrans (I := J.op) g₂) := rfl
        dsimp only
        rw [hi, hj, X.pb2_vcomp, X.pb2_vcomp]
        rw [(X.mcat unitCat).comp_assoc, (X.mcat unitCat).comp_assoc,
            (X.mcat unitCat).comp_assoc] }
  map := fun f =>
    { app := fun ij h =>
        (X.mcat unitCat).comp ((X.pb (pointFunctor ij.1)).map f) h
      naturality := fun {ij₁ ij₂} fg h => by
        rcases ij₁ with ⟨i₁, j₁⟩; rcases ij₂ with ⟨i₂, j₂⟩; rcases fg with ⟨f₁, f₂⟩
        have hnat := (X.pb2 (pointNatTrans f₁)).naturality f
        dsimp only at hnat ⊢
        rw [(X.mcat unitCat).comp_assoc, ← (X.mcat unitCat).comp_assoc ((X.pb (pointFunctor i₂)).map f),
            hnat, (X.mcat unitCat).comp_assoc] }
  map_id := fun x => by
    dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat]
    congr 1; funext ij h
    rcases ij with ⟨i, j⟩
    dsimp only
    rw [(X.pb (pointFunctor i)).map_id, (X.mcat unitCat).id_comp]
  map_comp := fun g f => by
    dsimp only [shiftPrederiv, vSetLargePrederiv, vSetLargeCat]
    congr 1; funext ij h
    rcases ij with ⟨i, j⟩
    dsimp only
    rw [(X.pb (pointFunctor i)).map_comp, (X.mcat unitCat).comp_assoc]

def yonedaPsIso (X : SmallMonPrederivator) (J : SmallCat) (a : (X.mcat J.op).Obj)
    {I K : SmallCat} (u : CatFunctor I K) (x : (X.toSmallPrederivator.cat K).Obj) :
    @LargeIso ((shiftPrederiv vSetLargePrederiv J).cat I)
      (((shiftPrederiv vSetLargePrederiv J).pb u).obj ((yonedaComp X J a K).obj x))
      ((yonedaComp X J a I).obj ((X.toSmallPrederivator.pb u).obj x)) where
  hom :=
    { app := fun ij h =>
        (X.mcat unitCat).comp (pbPointIso X u ij.1 x).hom h
      naturality := fun {ij₁ ij₂} fg h => by
        rcases ij₁ with ⟨i₁, j₁⟩; rcases ij₂ with ⟨i₂, j₂⟩; rcases fg with ⟨f₁, f₂⟩
        have hw := X.pb2_whiskerL u (pointNatTrans f₁) x
        have hstep : (X.mcat unitCat).comp (pbPointIso X u i₂ x).hom
            ((X.pb2 (pointNatTrans (I := K) (u.map f₁))).app x) =
            (X.mcat unitCat).comp ((X.pb2 (pointNatTrans f₁)).app ((X.pb u).obj x))
              (pbPointIso X u i₁ x).hom := by
          have haux : ∀ (F₁ F₂ : CatFunctor unitCat K)
              (hc₁ : CatFunctor.comp u (pointFunctor i₁) = F₁)
              (hc₂ : CatFunctor.comp u (pointFunctor i₂) = F₂)
              (η : CatNatTrans F₁ F₂)
              (hη : ∀ a, HEq (η.app a) (u.map f₁))
              (e₁ : (X.pb F₁).obj x = (X.pb (pointFunctor i₁)).obj ((X.pb u).obj x))
              (e₂ : (X.pb F₂).obj x = (X.pb (pointFunctor i₂)).obj ((X.pb u).obj x)),
              (X.mcat unitCat).comp (SmallCat.eqToHom e₂) ((X.pb2 η).app x) =
                (X.mcat unitCat).comp ((X.pb2 (pointNatTrans f₁)).app ((X.pb u).obj x))
                  (SmallCat.eqToHom e₁) := by
            intro F₁ F₂ hc₁ hc₂ η hη e₁ e₂
            cases hc₁; cases hc₂
            have hnt : η = CatNatTrans.whiskerL u (pointNatTrans f₁) := by
              cases η; dsimp only [CatNatTrans.whiskerL, pointNatTrans]
              congr 1; funext a; exact eq_of_heq (hη a)
            rw [hnt, hw]
            have hcancel : ∀ {p q : (X.mcat unitCat).Obj} (e e' : p = q),
                (X.mcat unitCat).comp (SmallCat.eqToHom e) (SmallCat.eqToHom e'.symm) =
                  (X.mcat unitCat).id q := by
              intro _ _ e e'; cases e; exact (X.mcat unitCat).id_comp _
            rw [← (X.mcat unitCat).comp_assoc, hcancel e₂ (X.pb_comp_obj u (pointFunctor i₂) x), (X.mcat unitCat).id_comp]
          exact haux _ _
            (by cases u with | mk _ _ mid _ => dsimp only [CatFunctor.comp, pointFunctor]; congr 1; funext _ _ _; exact mid _)
            (by cases u with | mk _ _ mid _ => dsimp only [CatFunctor.comp, pointFunctor]; congr 1; funext _ _ _; exact mid _)
            (pointNatTrans (I := K) (u.map f₁)) (fun _ => HEq.rfl) _ _
        dsimp only [yonedaComp, shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at h ⊢
        rw [← (X.mcat unitCat).comp_assoc, ← (X.mcat unitCat).comp_assoc,
            ← hstep, (X.mcat unitCat).comp_assoc, (X.mcat unitCat).comp_assoc] }
  inv :=
    { app := fun ij h =>
        (X.mcat unitCat).comp (pbPointIso X u ij.1 x).inv h
      naturality := fun {ij₁ ij₂} fg h => by
        rcases ij₁ with ⟨i₁, j₁⟩; rcases ij₂ with ⟨i₂, j₂⟩; rcases fg with ⟨f₁, f₂⟩
        have hw := X.pb2_whiskerL u (pointNatTrans f₁) x
        have hstep : (X.mcat unitCat).comp (pbPointIso X u i₂ x).inv
            ((X.pb2 (pointNatTrans f₁)).app ((X.pb u).obj x)) =
            (X.mcat unitCat).comp ((X.pb2 (pointNatTrans (I := K) (u.map f₁))).app x)
              (pbPointIso X u i₁ x).inv := by
          have haux : ∀ (F₁ F₂ : CatFunctor unitCat K)
              (hc₁ : CatFunctor.comp u (pointFunctor i₁) = F₁)
              (hc₂ : CatFunctor.comp u (pointFunctor i₂) = F₂)
              (η : CatNatTrans F₁ F₂)
              (hη : ∀ a, HEq (η.app a) (u.map f₁))
              (e₁ : (X.pb F₁).obj x = (X.pb (pointFunctor i₁)).obj ((X.pb u).obj x))
              (e₂ : (X.pb F₂).obj x = (X.pb (pointFunctor i₂)).obj ((X.pb u).obj x)),
              (X.mcat unitCat).comp (SmallCat.eqToHom e₂.symm)
                  ((X.pb2 (pointNatTrans f₁)).app ((X.pb u).obj x)) =
                (X.mcat unitCat).comp ((X.pb2 η).app x) (SmallCat.eqToHom e₁.symm) := by
            intro F₁ F₂ hc₁ hc₂ η hη e₁ e₂
            cases hc₁; cases hc₂
            have hnt : η = CatNatTrans.whiskerL u (pointNatTrans f₁) := by
              cases η; dsimp only [CatNatTrans.whiskerL, pointNatTrans]
              congr 1; funext a; exact eq_of_heq (hη a)
            rw [hnt, hw]
            have hcancel : ∀ {p q : (X.mcat unitCat).Obj} (e e' : p = q),
                (X.mcat unitCat).comp (SmallCat.eqToHom e') (SmallCat.eqToHom e.symm) =
                  (X.mcat unitCat).id q := by
              intro _ _ e e'; cases e; exact (X.mcat unitCat).id_comp _
            rw [(X.mcat unitCat).comp_assoc, (X.mcat unitCat).comp_assoc,
                hcancel e₁ (X.pb_comp_obj u (pointFunctor i₁) x), (X.mcat unitCat).comp_id]
          have hc1 : CatFunctor.comp u (pointFunctor i₁) = pointFunctor (u.obj i₁) :=
            by cases u with | mk _ _ mid _ => dsimp only [CatFunctor.comp, pointFunctor]; congr 1; funext _ _ _; exact mid _
          have hc2 : CatFunctor.comp u (pointFunctor i₂) = pointFunctor (u.obj i₂) :=
            by cases u with | mk _ _ mid _ => dsimp only [CatFunctor.comp, pointFunctor]; congr 1; funext _ _ _; exact mid _
          have he1 : (X.pb (pointFunctor (u.obj i₁))).obj x = (X.pb (pointFunctor i₁)).obj ((X.pb u).obj x) := by
            rw [← hc1]; exact X.pb_comp_obj u (pointFunctor i₁) x
          have he2 : (X.pb (pointFunctor (u.obj i₂))).obj x = (X.pb (pointFunctor i₂)).obj ((X.pb u).obj x) := by
            rw [← hc2]; exact X.pb_comp_obj u (pointFunctor i₂) x
          exact haux _ _ hc1 hc2 (pointNatTrans (I := K) (u.map f₁)) (fun _ => HEq.rfl) he1 he2
        dsimp only [yonedaComp, shiftPrederiv, vSetLargePrederiv, vSetLargeCat] at h ⊢
        rw [← (X.mcat unitCat).comp_assoc, ← (X.mcat unitCat).comp_assoc,
            ← hstep, (X.mcat unitCat).comp_assoc, (X.mcat unitCat).comp_assoc] }
  hom_inv := by
    dsimp only [yonedaComp, shiftPrederiv, vSetLargePrederiv, vSetLargeCat]
    congr 1; funext ij h
    rcases ij with ⟨i, j⟩
    dsimp only at h ⊢
    rw [← (X.mcat unitCat).comp_assoc, (pbPointIso X u i x).hom_inv,
        (X.mcat unitCat).id_comp]
  inv_hom := by
    dsimp only [yonedaComp, shiftPrederiv, vSetLargePrederiv, vSetLargeCat]
    congr 1; funext ij h
    rcases ij with ⟨i, j⟩
    dsimp only at h ⊢
    rw [← (X.mcat unitCat).comp_assoc, (pbPointIso X u i x).inv_hom,
        (X.mcat unitCat).id_comp]

def yonedaObj (X : SmallMonPrederivator) (J : SmallCat) (a : (X.mcat J.op).Obj) :
    PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J) where
  comp := yonedaComp X J a
  psIso := yonedaPsIso X J a
  psIso_nat := fun {I K} u {x y} f => by
    dsimp only [yonedaComp, yonedaPsIso, shiftPrederiv, vSetLargePrederiv, vSetLargeCat]
    congr 1; funext ij h
    rcases ij with ⟨i, j⟩
    dsimp only
    have hcm := X.pb_comp_map u (pointFunctor i) f
    have hstep : (X.mcat unitCat).comp ((X.pb (pointFunctor i)).map ((X.pb u).map f))
        (pbPointIso X u i x).hom =
        (X.mcat unitCat).comp (pbPointIso X u i y).hom
          ((X.pb (pointFunctor (u.obj i))).map f) := by
      have haux : ∀ (F : CatFunctor unitCat K) (hc : CatFunctor.comp u (pointFunctor i) = F)
          (ex : (X.pb F).obj x = (X.pb (pointFunctor i)).obj ((X.pb u).obj x))
          (ey : (X.pb F).obj y = (X.pb (pointFunctor i)).obj ((X.pb u).obj y)),
          (X.mcat unitCat).comp ((X.pb (pointFunctor i)).map ((X.pb u).map f)) (SmallCat.eqToHom ex) =
            (X.mcat unitCat).comp (SmallCat.eqToHom ey) ((X.pb F).map f) := by
        intro F hc ex ey; cases hc
        rw [hcm]
        have hcancel : ∀ {p q : (X.mcat unitCat).Obj} (e e' : p = q),
            (X.mcat unitCat).comp (SmallCat.eqToHom e) (SmallCat.eqToHom e'.symm) =
              (X.mcat unitCat).id q := by
          intro _ _ e e'; cases e; exact (X.mcat unitCat).id_comp _
        rw [← (X.mcat unitCat).comp_assoc, hcancel ey (X.pb_comp_obj u (pointFunctor i) y), (X.mcat unitCat).id_comp]
      exact haux _
        (by cases u with | mk _ _ mid _ => dsimp only [CatFunctor.comp, pointFunctor]; congr 1; funext _ _ _; exact mid _)
        _ _
    rw [← (X.mcat unitCat).comp_assoc, ← (X.mcat unitCat).comp_assoc, hstep]
  psIso_id := fun I x => by
    dsimp only [yonedaComp, yonedaPsIso, shiftPrederiv, vSetLargePrederiv, vSetLargeCat, LargeCat.eqToHom]
    congr 1; funext ij h
    rcases ij with ⟨i, j⟩
    dsimp only [pbPointIso] at h ⊢
    have hstep : ∀ {p q : (X.mcat I).Obj} (eid : p = q)
        (ecomp : (X.pb (pointFunctor i)).obj q = (X.pb (pointFunctor i)).obj p),
        (X.mcat unitCat).comp ((X.pb (pointFunctor i)).map (SmallCat.eqToHom eid))
          (SmallCat.eqToHom ecomp) = (X.mcat unitCat).id _ := by
      intro _ _ eid ecomp; cases eid; cases ecomp
      dsimp only [SmallCat.eqToHom]; rw [(X.pb (pointFunctor i)).map_id, (X.mcat unitCat).id_comp]
    rw [← (X.mcat unitCat).comp_assoc, hstep (X.pb_id_obj I x) _, (X.mcat unitCat).id_comp]
  psIso_comp := fun {I K L} v u x => by
    dsimp only [yonedaComp, yonedaPsIso, shiftPrederiv, vSetLargePrederiv, vSetLargeCat, LargeCat.eqToHom]
    congr 1; funext ij h
    rcases ij with ⟨i, j⟩
    dsimp only [pbPointIso, CatFunctor.comp] at h ⊢
    have hstep : ∀ {p q : (X.mcat I).Obj} {a b : (X.mcat unitCat).Obj}
        (e1 : p = q) (e2 : a = (X.pb (pointFunctor i)).obj p)
        (e3 : b = (X.pb (pointFunctor i)).obj q) (e4 : a = b),
        (X.mcat unitCat).comp ((X.pb (pointFunctor i)).map (SmallCat.eqToHom e1))
          (SmallCat.eqToHom e2) =
          (X.mcat unitCat).comp (SmallCat.eqToHom e3) (SmallCat.eqToHom e4) := by
      intro _ _ _ _ e1 e2 e3 e4; cases e1; cases e4; cases e2; cases e3
      dsimp only [SmallCat.eqToHom]; rw [(X.pb (pointFunctor i)).map_id, (X.mcat unitCat).id_comp]
    rw [← (X.mcat unitCat).comp_assoc, ← (X.mcat unitCat).comp_assoc]
    exact congrArg (fun k => (X.mcat unitCat).comp k h) (hstep _ _ _ _)
  psIso_2cell := fun {I K} {u v} α x => by
    dsimp only [yonedaComp, yonedaPsIso, shiftPrederiv, vSetLargePrederiv, vSetLargeCat,
      prodNatTrans, CatNatTrans.id]
    congr 1; funext ij h
    rcases ij with ⟨i, j⟩
    dsimp only
    have hwr := X.pb2_whiskerR α (pointFunctor i) x
    have hstep : (X.mcat unitCat).comp ((X.pb (pointFunctor i)).map ((X.pb2 α).app x))
        (pbPointIso X u i x).hom =
        (X.mcat unitCat).comp (pbPointIso X v i x).hom
          ((X.pb2 (pointNatTrans (α.app i))).app x) := by
      have haux : ∀ (Fu Fv : CatFunctor unitCat K)
          (hcu : CatFunctor.comp u (pointFunctor i) = Fu)
          (hcv : CatFunctor.comp v (pointFunctor i) = Fv)
          (η : CatNatTrans Fu Fv)
          (hη : ∀ a, HEq (η.app a) (α.app i))
          (eu : (X.pb Fu).obj x = (X.pb (pointFunctor i)).obj ((X.pb u).obj x))
          (ev : (X.pb Fv).obj x = (X.pb (pointFunctor i)).obj ((X.pb v).obj x)),
          (X.mcat unitCat).comp ((X.pb (pointFunctor i)).map ((X.pb2 α).app x))
              (SmallCat.eqToHom eu) =
            (X.mcat unitCat).comp (SmallCat.eqToHom ev) ((X.pb2 η).app x) := by
        intro Fu Fv hcu hcv η hη eu ev
        cases hcu; cases hcv
        have hnt : η = CatNatTrans.whiskerR α (pointFunctor i) := by
          cases η; dsimp only [CatNatTrans.whiskerR, pointFunctor]
          congr 1; funext a; exact eq_of_heq (hη a)
        rw [hnt, hwr]
        have hcancel : ∀ {p q : (X.mcat unitCat).Obj} (e e' : p = q),
            (X.mcat unitCat).comp (SmallCat.eqToHom e) (SmallCat.eqToHom e'.symm) =
              (X.mcat unitCat).id q := by
          intro _ _ e e'; cases e; exact (X.mcat unitCat).id_comp _
        rw [← (X.mcat unitCat).comp_assoc, hcancel ev (X.pb_comp_obj v (pointFunctor i) x), (X.mcat unitCat).id_comp]
      exact haux _ _
        (by cases u with | mk _ _ mid _ => dsimp only [CatFunctor.comp, pointFunctor]; congr 1; funext _ _ _; exact mid _)
        (by cases v with | mk _ _ mid _ => dsimp only [CatFunctor.comp, pointFunctor]; congr 1; funext _ _ _; exact mid _)
        (pointNatTrans (α.app i)) (fun _ => HEq.rfl) _ _
    have hjid : pointNatTrans (I := J.op) (J.id j) =
        CatNatTrans.id (pointFunctor (I := J.op) j) := rfl
    rw [hjid, X.pb2_id, (X.mcat unitCat).comp_id, ← (X.mcat unitCat).comp_assoc,
        ← (X.mcat unitCat).comp_assoc, hstep]

def yonedaFunctor (X : SmallMonPrederivator) (J : SmallCat) :
    SmallToLargeFunctor ((X.mcat J.op).op).toSmallCat
      (internalHomCat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J)) where
  obj := yonedaObj X J
  map := fun {a b} f =>
    { app := fun I x =>
        { app := fun ij (h : (X.mcat unitCat).Hom
              ((X.pb (pointFunctor (I := J.op) ij.2)).obj a)
              ((X.pb (pointFunctor ij.1)).obj x)) =>
            (X.mcat unitCat).comp h ((X.pb (pointFunctor (I := J.op) ij.2)).map f)
          naturality := fun {ij₁ ij₂} fg h => by
            rcases ij₁ with ⟨i₁, j₁⟩; rcases ij₂ with ⟨i₂, j₂⟩; rcases fg with ⟨f₁, f₂⟩
            dsimp only [MonSmallCat.op] at a b f
            have hnat := (X.pb2 (pointNatTrans (I := J.op) f₂)).naturality f
            dsimp only [yonedaObj, yonedaComp] at hnat h ⊢
            rw [(X.mcat unitCat).comp_assoc, (X.mcat unitCat).comp_assoc,
                hnat, (X.mcat unitCat).comp_assoc] }
      naturality := fun I {_ _} g => by
        dsimp only [yonedaObj, yonedaComp, yonedaPsIso, shiftPrederiv, vSetLargePrederiv, vSetLargeCat]
        congr 1; funext ij h
        exact ((X.mcat unitCat).comp_assoc _ _ _).symm
      ps_compat := fun u x => by
        dsimp only [yonedaObj, yonedaComp, yonedaPsIso, shiftPrederiv, vSetLargePrederiv, vSetLargeCat]
        congr 1; funext ij h
        exact (X.mcat unitCat).comp_assoc _ _ _ }
  map_id := fun a => by
    dsimp only [MonSmallCat.op] at a
    dsimp only [MonSmallCat.op, internalHomCat, shiftPrederiv, vSetLargePrederiv, vSetLargeCat]
    congr 1; funext I x; congr 1; funext ij h
    rcases ij with ⟨i, j⟩
    dsimp only at h ⊢
    rw [(X.pb (pointFunctor (I := J.op) j)).map_id, (X.mcat unitCat).comp_id]
  map_comp := fun {a b c} g f => by
    dsimp only [MonSmallCat.op] at a b c g f
    dsimp only [MonSmallCat.op, internalHomCat, shiftPrederiv, vSetLargePrederiv, vSetLargeCat]
    congr 1; funext I x; congr 1; funext ij h
    rcases ij with ⟨i, j⟩
    dsimp only at h ⊢
    rw [(X.pb (pointFunctor (I := J.op) j)).map_comp, (X.mcat unitCat).comp_assoc]

structure YonedaEnd (X : SmallMonPrederivator) (J : SmallCat) (a : (X.mcat J.op).Obj)
    (R : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J)) : Type 1 where
  val : ∀ j : J.Obj,
    ((R.comp unitCat).obj ((X.pb (pointFunctor (I := J.op) j)).obj a)).obj (PUnit.unit, j)
  dinat : ∀ {j₁ j₂ : J.Obj} (g : J.Hom j₁ j₂),
    ((R.comp unitCat).obj ((X.pb (pointFunctor (I := J.op) j₁)).obj a)).map (PUnit.unit, g) (val j₁) =
      ((R.comp unitCat).map ((X.pb2 (pointNatTrans (I := J.op) g)).app a)).app (PUnit.unit, j₂) (val j₂)

/-! ### 7. Main Theorem (MathOverflow 290023) -/

theorem main :
    -- Part 1: Pointwise monoidal structure on `[[X, V]](J)` for every small prederivator `X`
    -- and every monoidal prederivator `(V, MV)`
    (∀ (X : SmallPrederivator) (V : LargePrederivator) (MV : MonPrederivStructureOn V)
        (J : SmallCat),
      Nonempty { M : MonStructureOn (internalHomCat X (shiftPrederiv V J)) //
        (∀ (P Q : PsdNat X (shiftPrederiv V J)) (I : SmallCat) (x : (X.cat I).Obj),
          ((M.tensorObj P Q).comp I).obj x =
            (MV.mon (prodCat I J)).tensorObj ((P.comp I).obj x) ((Q.comp I).obj x)) ∧
        (∀ (I : SmallCat) (x : (X.cat I).Obj),
          (M.unitObj.comp I).obj x = (MV.mon (prodCat I J)).unitObj) }) ∧
    -- Part 2: Day convolution monoidal prederivator on `[[X, VSet]]`, Im-Kelly universal property,
    -- strong monoidality of the Yoneda morphism, and prederivator Yoneda lemma
    (∀ (X : SmallMonPrederivator),
      Nonempty { D : MonPrederivStructureOn (internalHomVSetPrederiv X.toSmallPrederivator) //
        (∀ (J : SmallCat)
            (P Q R : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J)),
          Nonempty (Equiv1
            (Modification ((D.mon J).tensorObj P Q) R)
            (Modification (extProd X J P Q) (precompTensor X J R)))) ∧
        (∀ J : SmallCat,
          Nonempty (StrongMonFunctorOn (X.mcat J.op).op (D.mon J) (yonedaFunctor X J))) ∧
        (∀ (J : SmallCat) (a : (X.mcat J.op).Obj)
            (R : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv J)),
          Nonempty (Equiv1 (Modification (yonedaObj X J a) R) (YonedaEnd X J a R))) }) ∧
    -- Part 3: Concrete separation benchmark (Day convolution ≠ pointwise tensor product)
    (∃ (X : SmallMonPrederivator) (a b c : (X.mcat unitCat.op).Obj),
      (∀ (D : MonPrederivStructureOn (internalHomVSetPrederiv X.toSmallPrederivator)),
        (∀ P Q R : PsdNat X.toSmallPrederivator (shiftPrederiv vSetLargePrederiv unitCat),
          Nonempty (Equiv1
            (Modification ((D.mon unitCat).tensorObj P Q) R)
            (Modification (extProd X unitCat P Q) (precompTensor X unitCat R)))) →
        Nonempty ((((D.mon unitCat).tensorObj (yonedaObj X unitCat a) (yonedaObj X unitCat b)).comp
          unitCat).obj c |>.obj (PUnit.unit, PUnit.unit))) ∧
      ((((vSetMon (prodCat unitCat unitCat)).tensorObj
          (((yonedaObj X unitCat a).comp unitCat).obj c)
          (((yonedaObj X unitCat b).comp unitCat).obj c))).obj (PUnit.unit, PUnit.unit) → False)) := by
  sorry

end OMA.S_mo_290023
