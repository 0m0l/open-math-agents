import Mathlib.Init

/-!
# MathOverflow 219524: Interaction of the HHR Norm Functor with Cotensors

We formalize the canonical comparison morphism from Hill–Hopkins–Ravenel Remark A.55
for a strong symmetric monoidal functor `N : C → D` between closed symmetric monoidal
categories:
  `Phi_{X, E} : N(F(X, E)) → F(N(X), N(E))`
together with:
  (0) a non-triviality witness for the closed symmetric monoidal framework;
  (1) the positive theorem that `Phi_{X, E}` is an isomorphism whenever `X` is strongly
      dualizable (modeling finite `H`-CW complexes); and
  (2) the concrete `C_2`-equivariant norm on `F_2`-vector spaces (modeling `pi_0` of
      `N_e^{C_2}(F(V_I S^0, H F_2)) → F(N_e^{C_2}(V_I S^0), N_e^{C_2}(H F_2))`),
      showing `C_2`-equivariance for all index sets `I`, bijectivity for all finite
      `I = Fin n`, and failure of surjectivity for the countable discrete cofibrant
      index set `I = Nat` (witnessed by the `C_2`-invariant Kronecker delta matrix).
-/

namespace OMA.S_mo_219524

/-! ## Part A: Closed Symmetric Monoidal Categories and Strong Monoidal Functors -/

structure CatIso {Obj : Type} (Hom : Obj → Obj → Type)
    (id : ∀ X, Hom X X)
    (comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z)
    (X Y : Obj) where
  hom : Hom X Y
  inv : Hom Y X
  inv_hom : comp inv hom = id X
  hom_inv : comp hom inv = id Y

structure ClosedSymMonCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  tensorObj : Obj → Obj → Obj
  tensorMap : ∀ {X₁ Y₁ X₂ Y₂}, Hom X₁ Y₁ → Hom X₂ Y₂ →
    Hom (tensorObj X₁ X₂) (tensorObj Y₁ Y₂)
  tensor_id : ∀ X Y, tensorMap (id X) (id Y) = id (tensorObj X Y)
  tensor_comp : ∀ {X₁ Y₁ Z₁ X₂ Y₂ Z₂}
    (g₁ : Hom Y₁ Z₁) (f₁ : Hom X₁ Y₁) (g₂ : Hom Y₂ Z₂) (f₂ : Hom X₂ Y₂),
    tensorMap (comp g₁ f₁) (comp g₂ f₂) = comp (tensorMap g₁ g₂) (tensorMap f₁ f₂)
  unit : Obj
  assoc : ∀ X Y Z, CatIso Hom id comp
    (tensorObj (tensorObj X Y) Z) (tensorObj X (tensorObj Y Z))
  assoc_nat : ∀ {X₁ Y₁ X₂ Y₂ X₃ Y₃}
    (f₁ : Hom X₁ Y₁) (f₂ : Hom X₂ Y₂) (f₃ : Hom X₃ Y₃),
    comp (assoc Y₁ Y₂ Y₃).hom (tensorMap (tensorMap f₁ f₂) f₃) =
    comp (tensorMap f₁ (tensorMap f₂ f₃)) (assoc X₁ X₂ X₃).hom
  leftUnitor : ∀ X, CatIso Hom id comp (tensorObj unit X) X
  leftUnitor_nat : ∀ {X Y} (f : Hom X Y),
    comp (leftUnitor Y).hom (tensorMap (id unit) f) = comp f (leftUnitor X).hom
  rightUnitor : ∀ X, CatIso Hom id comp (tensorObj X unit) X
  rightUnitor_nat : ∀ {X Y} (f : Hom X Y),
    comp (rightUnitor Y).hom (tensorMap f (id unit)) = comp f (rightUnitor X).hom
  pentagon : ∀ W X Y Z,
    comp (assoc W X (tensorObj Y Z)).hom (assoc (tensorObj W X) Y Z).hom =
    comp (tensorMap (id W) (assoc X Y Z).hom)
      (comp (assoc W (tensorObj X Y) Z).hom (tensorMap (assoc W X Y).hom (id Z)))
  triangle : ∀ X Y,
    comp (tensorMap (id X) (leftUnitor Y).hom) (assoc X unit Y).hom =
    tensorMap (rightUnitor X).hom (id Y)
  braiding : ∀ X Y, CatIso Hom id comp (tensorObj X Y) (tensorObj Y X)
  braiding_nat : ∀ {X₁ Y₁ X₂ Y₂} (f₁ : Hom X₁ Y₁) (f₂ : Hom X₂ Y₂),
    comp (braiding Y₁ Y₂).hom (tensorMap f₁ f₂) =
    comp (tensorMap f₂ f₁) (braiding X₁ X₂).hom
  braiding_symm : ∀ X Y,
    comp (braiding Y X).hom (braiding X Y).hom = id (tensorObj X Y)
  ihom : Obj → Obj → Obj
  ev : ∀ X E, Hom (tensorObj (ihom X E) X) E
  curry : ∀ {Z X E}, Hom (tensorObj Z X) E → Hom Z (ihom X E)
  ev_curry : ∀ {Z X E} (f : Hom (tensorObj Z X) E),
    comp (ev X E) (tensorMap (curry f) (id X)) = f
  curry_ev : ∀ {Z X E} (g : Hom Z (ihom X E)),
    curry (comp (ev X E) (tensorMap g (id X))) = g

def IsIso (C : ClosedSymMonCat) {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∃ g : C.Hom Y X, C.comp g f = C.id X ∧ C.comp f g = C.id Y

structure StrongSymMonFunctor (C D : ClosedSymMonCat) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)
  eps : CatIso D.Hom D.id D.comp D.unit (obj C.unit)
  mu : ∀ X Y, CatIso D.Hom D.id D.comp (D.tensorObj (obj X) (obj Y)) (obj (C.tensorObj X Y))
  mu_nat : ∀ {X₁ Y₁ X₂ Y₂} (f₁ : C.Hom X₁ Y₁) (f₂ : C.Hom X₂ Y₂),
    D.comp (mu Y₁ Y₂).hom (D.tensorMap (map f₁) (map f₂)) =
    D.comp (map (C.tensorMap f₁ f₂)) (mu X₁ X₂).hom
  mu_assoc : ∀ X Y Z,
    D.comp (map (C.assoc X Y Z).hom)
      (D.comp (mu (C.tensorObj X Y) Z).hom (D.tensorMap (mu X Y).hom (D.id (obj Z)))) =
    D.comp (mu X (C.tensorObj Y Z)).hom
      (D.comp (D.tensorMap (D.id (obj X)) (mu Y Z).hom) (D.assoc (obj X) (obj Y) (obj Z)).hom)
  mu_leftUnitor : ∀ X,
    D.comp (map (C.leftUnitor X).hom)
      (D.comp (mu C.unit X).hom (D.tensorMap eps.hom (D.id (obj X)))) =
    (D.leftUnitor (obj X)).hom
  mu_rightUnitor : ∀ X,
    D.comp (map (C.rightUnitor X).hom)
      (D.comp (mu X C.unit).hom (D.tensorMap (D.id (obj X)) eps.hom)) =
    (D.rightUnitor (obj X)).hom
  mu_braiding : ∀ X Y,
    D.comp (map (C.braiding X Y).hom) (mu X Y).hom =
    D.comp (mu Y X).hom (D.braiding (obj X) (obj Y)).hom

/-- The canonical HHR Remark A.55 comparison morphism `N(F(X, E)) → F(N(X), N(E))`. -/
def hhrPhi (C D : ClosedSymMonCat) (N : StrongSymMonFunctor C D) (X E : C.Obj) :
    D.Hom (N.obj (C.ihom X E)) (D.ihom (N.obj X) (N.obj E)) :=
  D.curry (D.comp (N.map (C.ev X E)) (N.mu (C.ihom X E) X).hom)

/-- Strong dualizability (right dual `dual`, coevaluation `coev`, evaluation `eval`). -/
structure IsDualizable (C : ClosedSymMonCat) (X : C.Obj) where
  dual : C.Obj
  coev : C.Hom C.unit (C.tensorObj X dual)
  eval : C.Hom (C.tensorObj dual X) C.unit
  zig :
    C.comp (C.rightUnitor X).hom
      (C.comp (C.tensorMap (C.id X) eval)
        (C.comp (C.assoc X dual X).hom
          (C.comp (C.tensorMap coev (C.id X)) (C.leftUnitor X).inv))) = C.id X
  zag :
    C.comp (C.leftUnitor dual).hom
      (C.comp (C.tensorMap eval (C.id dual))
        (C.comp (C.assoc dual X dual).inv
          (C.comp (C.tensorMap (C.id dual) coev) (C.rightUnitor dual).inv))) = C.id dual

/-! ## Part B: Concrete `C_2`-Equivariant Norm on `F_2`-Vector Spaces -/

/-- An `F_2`-vector space (abelian group of exponent 2). -/
structure F2Vec where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_self : ∀ x, add x x = zero

/-- The 1-dimensional ground `F_2`-vector space. -/
def f2Ground : F2Vec where
  Carrier := Bool
  zero := false
  add := xor
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_self := by decide

/-- The product (cotensor over a discrete index set `I`) `F(I, V) = (I → V)`. -/
def f2Prod (I : Type) (V : F2Vec) : F2Vec where
  Carrier := I → V.Carrier
  zero := fun _ => V.zero
  add := fun f g i => V.add (f i) (g i)
  add_assoc := fun f g h => funext fun i => V.add_assoc (f i) (g i) (h i)
  add_comm := fun f g => funext fun i => V.add_comm (f i) (g i)
  zero_add := fun f => funext fun i => V.zero_add (f i)
  add_self := fun f => funext fun i => V.add_self (f i)

/-- Relation generating the algebraic tensor product `A ⊗_{F_2} B` on formal sums of pure tensors. -/
inductive TensorRel (A B : F2Vec) :
    List (A.Carrier × B.Carrier) → List (A.Carrier × B.Carrier) → Prop where
  | refl (l) : TensorRel A B l l
  | symm {l₁ l₂} : TensorRel A B l₁ l₂ → TensorRel A B l₂ l₁
  | trans {l₁ l₂ l₃} : TensorRel A B l₁ l₂ → TensorRel A B l₂ l₃ → TensorRel A B l₁ l₃
  | append_congr {l₁ l₂ r₁ r₂} :
      TensorRel A B l₁ l₂ → TensorRel A B r₁ r₂ → TensorRel A B (l₁ ++ r₁) (l₂ ++ r₂)
  | append_comm (l₁ l₂) : TensorRel A B (l₁ ++ l₂) (l₂ ++ l₁)
  | dup_self (p) : TensorRel A B [p, p] []
  | add_left (a₁ a₂ b) : TensorRel A B [(A.add a₁ a₂, b)] [(a₁, b), (a₂, b)]
  | add_right (a b₁ b₂) : TensorRel A B [(a, B.add b₁ b₂)] [(a, b₁), (a, b₂)]
  | zero_left (b) : TensorRel A B [(A.zero, b)] []
  | zero_right (a) : TensorRel A B [(a, B.zero)] []

/-- The algebraic tensor product `A ⊗_{F_2} B`. -/
abbrev F2Tensor (A B : F2Vec) : Type := Quot (TensorRel A B)

def pureTensor {A B : F2Vec} (a : A.Carrier) (b : B.Carrier) : F2Tensor A B :=
  Quot.mk (TensorRel A B) [(a, b)]

/-- List-level evaluation of `V ⊗_{F_2} W` into an `F_2`-vector space `Z` via a bilinear map. -/
def evalList {A B Z : F2Vec} (phi : A.Carrier → B.Carrier → Z.Carrier) :
    List (A.Carrier × B.Carrier) → Z.Carrier
  | [] => Z.zero
  | (a, b) :: rest => Z.add (phi a b) (evalList phi rest)

def liftBilinear {A B Z : F2Vec} (phi : A.Carrier → B.Carrier → Z.Carrier)
    (hL : ∀ a₁ a₂ b, phi (A.add a₁ a₂) b = Z.add (phi a₁ b) (phi a₂ b))
    (hR : ∀ a b₁ b₂, phi a (B.add b₁ b₂) = Z.add (phi a b₁) (phi a b₂))
    (h0L : ∀ b, phi A.zero b = Z.zero)
    (h0R : ∀ a, phi a B.zero = Z.zero) :
    F2Tensor A B → Z.Carrier :=
  Quot.lift (evalList phi) (by
    have hApp : ∀ l₁ l₂, evalList phi (l₁ ++ l₂) = Z.add (evalList phi l₁) (evalList phi l₂) := by
      intro l₁ l₂
      induction l₁ with
      | nil => exact (Z.zero_add _).symm
      | cons p rest ih => simp only [List.cons_append, evalList, ih, Z.add_assoc]
    intro l₁ l₂ h
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | append_congr _ _ ih1 ih2 => rw [hApp, hApp, ih1, ih2]
    | append_comm l₁ l₂ => rw [hApp, hApp, Z.add_comm]
    | dup_self p =>
        cases p with
        | mk a b =>
            simp only [evalList]
            rw [Z.add_comm (phi a b) Z.zero, Z.zero_add, Z.add_self]
    | add_left a₁ a₂ b =>
        simp only [evalList]
        rw [hL, Z.add_comm (phi a₂ b) Z.zero, Z.zero_add, Z.add_comm _ Z.zero, Z.zero_add]
    | add_right a b₁ b₂ =>
        simp only [evalList]
        rw [hR, Z.add_comm (phi a b₂) Z.zero, Z.zero_add, Z.add_comm _ Z.zero, Z.zero_add]
    | zero_left b =>
        simp only [evalList]
        rw [h0L, Z.zero_add]
    | zero_right a =>
        simp only [evalList]
        rw [h0R, Z.zero_add])

/-- The `C_2`-swap involution on `A ⊗_{F_2} A`. -/
def swapTensorList {A : F2Vec} :
    List (A.Carrier × A.Carrier) → List (A.Carrier × A.Carrier)
  | [] => []
  | (a, b) :: rest => (b, a) :: swapTensorList rest

def swapTensor {A : F2Vec} : F2Tensor A A → F2Tensor A A :=
  Quot.lift (fun l => Quot.mk (TensorRel A A) (swapTensorList l)) (by
    have hApp : ∀ l₁ l₂ : List (A.Carrier × A.Carrier),
        swapTensorList (l₁ ++ l₂) = swapTensorList l₁ ++ swapTensorList l₂ := by
      intro l₁ l₂
      induction l₁ with
      | nil => rfl
      | cons p rest ih =>
          cases p with
          | mk a b => simp only [List.cons_append, swapTensorList, ih]
    intro l₁ l₂ h
    apply Quot.sound
    induction h with
    | refl _ => exact TensorRel.refl _
    | symm _ ih => exact TensorRel.symm ih
    | trans _ _ ih1 ih2 => exact TensorRel.trans ih1 ih2
    | append_congr _ _ ih1 ih2 =>
        rw [hApp, hApp]
        exact TensorRel.append_congr ih1 ih2
    | append_comm l₁ l₂ =>
        rw [hApp, hApp]
        exact TensorRel.append_comm _ _
    | dup_self p =>
        cases p with
        | mk a b => exact TensorRel.dup_self (b, a)
    | add_left a₁ a₂ b => exact TensorRel.add_right b a₁ a₂
    | add_right a b₁ b₂ => exact TensorRel.add_left b₁ b₂ a
    | zero_left b => exact TensorRel.zero_right b
    | zero_right a => exact TensorRel.zero_left a)

/-- Addition on `F2Tensor A B` induced by list concatenation. -/
def f2TensorAdd {A B : F2Vec} : F2Tensor A B → F2Tensor A B → F2Tensor A B :=
  Quot.lift
    (fun l₁ =>
      Quot.lift (fun l₂ => Quot.mk (TensorRel A B) (l₁ ++ l₂))
        (fun _ _ h₂ => Quot.sound (TensorRel.append_congr (TensorRel.refl l₁) h₂)))
    (fun _ _ h₁ => funext fun q => by
      induction q using Quot.ind with
      | _ l₂ => exact Quot.sound (TensorRel.append_congr h₁ (TensorRel.refl l₂)))

/-- The `F_2`-vector space structure on `A ⊗_{F_2} B`. -/
def f2TensorVec (A B : F2Vec) : F2Vec where
  Carrier := F2Tensor A B
  zero := Quot.mk (TensorRel A B) []
  add := f2TensorAdd
  add_assoc := fun x y z => by
    induction x using Quot.ind with
    | _ l₁ =>
      induction y using Quot.ind with
      | _ l₂ =>
        induction z using Quot.ind with
        | _ l₃ =>
          change Quot.mk (TensorRel A B) ((l₁ ++ l₂) ++ l₃) =
            Quot.mk (TensorRel A B) (l₁ ++ (l₂ ++ l₃))
          rw [List.append_assoc]
  add_comm := fun x y => by
    induction x using Quot.ind with
    | _ l₁ =>
      induction y using Quot.ind with
      | _ l₂ => exact Quot.sound (TensorRel.append_comm l₁ l₂)
  zero_add := fun x => by
    induction x using Quot.ind with
    | _ l => rfl
  add_self := fun x => by
    induction x using Quot.ind with
    | _ l =>
      change Quot.mk (TensorRel A B) (l ++ l) = Quot.mk (TensorRel A B) []
      induction l with
      | nil => rfl
      | cons p rest ih =>
          have h1 : TensorRel A B ((p :: rest) ++ (p :: rest)) (([p, p] ++ rest) ++ rest) := by
            have ha : ([p] ++ rest) ++ ([p] ++ rest) = (p :: rest) ++ (p :: rest) := rfl
            rw [← ha]
            apply TensorRel.trans
              (TensorRel.append_congr (TensorRel.refl _) (TensorRel.append_comm [p] rest))
            have hb : ([p] ++ rest) ++ (rest ++ [p]) = ([p] ++ (rest ++ rest)) ++ [p] := by
              simp only [List.append_assoc]
            rw [hb]
            apply TensorRel.trans (TensorRel.append_comm _ [p])
            have hc : [p] ++ ([p] ++ (rest ++ rest)) = ([p, p] ++ rest) ++ rest := by
              simp only [List.append_assoc]; rfl
            rw [hc]
            exact TensorRel.refl _
          have h2 : TensorRel A B (([p, p] ++ rest) ++ rest) (rest ++ rest) := by
            have hd : ([] ++ rest) ++ rest = rest ++ rest := rfl
            rw [← hd]
            exact TensorRel.append_congr
              (TensorRel.append_congr (TensorRel.dup_self p) (TensorRel.refl rest))
              (TensorRel.refl rest)
          exact (Quot.sound (TensorRel.trans h1 h2)).trans ih

/-- The `C_2`-swap involution on `(I × I) → (V ⊗_{F_2} V)`. -/
def swapProd (I : Type) (V : F2Vec) (M : I × I → F2Tensor V V) : I × I → F2Tensor V V :=
  fun p => swapTensor (M (p.2, p.1))

/-- The canonical `C_2`-equivariant norm comparison map
    `N_e^{C_2}(F(I, V)) = (I → V) ⊗_{F_2} (I → V) → ((I × I) → (V ⊗_{F_2} V)) = F(N_e^{C_2}(I), N_e^{C_2}(V))`. -/
def normPhi (I : Type) (V : F2Vec) :
    F2Tensor (f2Prod I V) (f2Prod I V) → (I × I → F2Tensor V V) :=
  liftBilinear (A := f2Prod I V) (B := f2Prod I V) (Z := f2Prod (I × I) (f2TensorVec V V))
    (fun f g p => pureTensor (f p.1) (g p.2))
    (fun f₁ f₂ g => funext fun p => Quot.sound (TensorRel.add_left (f₁ p.1) (f₂ p.1) (g p.2)))
    (fun f g₁ g₂ => funext fun p => Quot.sound (TensorRel.add_right (f p.1) (g₁ p.2) (g₂ p.2)))
    (fun g => funext fun p => Quot.sound (TensorRel.zero_left (g p.2)))
    (fun f => funext fun p => Quot.sound (TensorRel.zero_right (f p.1)))

/-- The `C_2`-invariant Kronecker delta matrix in `(Nat × Nat) → (F_2 ⊗_{F_2} F_2)`. -/
def kroneckerDelta : Nat × Nat → F2Tensor f2Ground f2Ground :=
  fun p => if p.1 = p.2 then pureTensor true true else Quot.mk (TensorRel f2Ground f2Ground) []

/-! ## Main Theorem -/

/-- Complete resolution of MathOverflow 219524:
(0) Non-triviality witness of the closed symmetric monoidal framework;
(1) Positive characterization: `hhrPhi` is an isomorphism for every strongly dualizable `X`;
(2) Concrete `C_2`-equivariant norm comparison `normPhi`:
    - `C_2`-equivariant for every index set `I` and `F_2`-vector space `V`,
    - bijective for every finite discrete index set `I = Fin n` and `V = f2Ground`,
    - NOT surjective for the countable discrete cofibrant index set `I = Nat` and `V = f2Ground`
      (the `C_2`-invariant `kroneckerDelta` lies outside the image of `normPhi`). -/
theorem main :
    (∃ (C D : ClosedSymMonCat) (N : StrongSymMonFunctor C D) (X : C.Obj),
      Nonempty (IsDualizable C X) ∧ ∃ (f g : D.Hom (N.obj X) (N.obj X)), f ≠ g) ∧
    (∀ (C D : ClosedSymMonCat) (N : StrongSymMonFunctor C D) (X E : C.Obj),
      IsDualizable C X → IsIso D (hhrPhi C D N X E)) ∧
    ((∀ (I : Type) (V : F2Vec) (t : F2Tensor (f2Prod I V) (f2Prod I V)),
        normPhi I V (swapTensor t) = swapProd I V (normPhi I V t)) ∧
     (∀ (n : Nat),
        (∀ t₁ t₂, normPhi (Fin n) f2Ground t₁ = normPhi (Fin n) f2Ground t₂ → t₁ = t₂) ∧
        (∀ M, ∃ t, normPhi (Fin n) f2Ground t = M)) ∧
     (swapProd Nat f2Ground kroneckerDelta = kroneckerDelta ∧
      ¬ ∃ t, normPhi Nat f2Ground t = kroneckerDelta)) := by
  sorry

end OMA.S_mo_219524
