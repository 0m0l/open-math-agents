import Mathlib.Logic.Basic

/-!
# MathOverflow 428430: Transporting $\mathbb{E}_n$-monoidal structures between categories

Given a symmetric monoidal category $(\mathcal{C}, \otimes_{\mathcal{C}}, \mathbf{1}_{\mathcal{C}})$
and a retraction pair $A : \mathcal{C} \to \mathcal{D}$, $B : \mathcal{D} \to \mathcal{C}$
with $A \circ B \cong \mathrm{id}_{\mathcal{D}}$, under what conditions does the induced
operation
$$X \otimes_{\mathcal{D}} Y := A(B(X) \otimes_{\mathcal{C}} B(Y)), \qquad
  f \otimes_{\mathcal{D}} g := A(B(f) \otimes_{\mathcal{C}} B(g)), \qquad
  \mathbf{1}_{\mathcal{D}} := A(\mathbf{1}_{\mathcal{C}})$$
assemble into a canonical monoidal / braided / symmetric monoidal structure on $\mathcal{D}$
satisfying all coherences (pentagon, triangle, both hexagons, and symmetry)?

We formalize this constructively with zero `Classical.choice`:
1. **Day's Reflection Theorem (localization compatibility, cf. Lurie HA Prop. 2.2.1.9)**:
   If $A \dashv B$ is a reflective localization ($A \circ B \cong \mathrm{id}_{\mathcal{D}}$)
   such that $A(\eta_X \otimes \mathrm{id}_Y)$ and $A(\mathrm{id}_X \otimes \eta_Y)$ are
   isomorphisms for all $X, Y \in \mathcal{C}$, then $\mathcal{D}$ inherits a canonical
   symmetric monoidal structure with the induced operation above, and $A : \mathcal{C} \to \mathcal{D}$
   is a strong symmetric monoidal functor.
2. **Tensor-closure transport (reflective subcategory closed under $\otimes_{\mathcal{C}}$)**:
   If $A \dashv B$ is a reflective localization such that $\eta_{B(X) \otimes B(Y)}$ and
   $\eta_{\mathbf{1}_{\mathcal{C}}}$ are isomorphisms for all $X, Y \in \mathcal{D}$, then
   $\mathcal{D}$ inherits a canonical symmetric monoidal structure with the same induced
   operation, and $B : \mathcal{D} \to \mathcal{C}$ is a strong symmetric monoidal functor.
3. **Sharp necessity counterexample**:
   For a strict retract $A \circ B = \mathrm{id}_{\mathcal{D}}$ of the discrete strict
   symmetric monoidal category $(\mathbb{N}, +, 0)$ onto $\mathrm{Fin}\,3$ without
   localization compatibility or tensor-closure, no associator isomorphism can exist for
   $X \otimes_{\mathcal{D}} Y = A(B(X) + B(Y))$.
-/

namespace OMA.S_mo_428430

universe u

/-! ## Part 1: Categories, isomorphisms, adjunctions, and symmetric monoidal structures -/

/-- A small $1$-category. -/
structure Cat where
  Obj : Type u
  Hom : Obj → Obj → Type u
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- A constructive isomorphism in a category. -/
structure Iso (C : Cat.{u}) (X Y : C.Obj) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  inv_hom : C.comp inv hom = C.id X
  hom_inv : C.comp hom inv = C.id Y

/-- A functor between categories. -/
structure CatFunctor (C D : Cat.{u}) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- An adjunction $L \dashv R$ given by unit, counit, naturality, and both triangle identities. -/
structure Adjunction {C D : Cat.{u}} (L : CatFunctor C D) (R : CatFunctor D C) where
  unit : ∀ X : C.Obj, C.Hom X (R.obj (L.obj X))
  counit : ∀ Y : D.Obj, D.Hom (L.obj (R.obj Y)) Y
  unit_nat : ∀ {X₁ X₂ : C.Obj} (f : C.Hom X₁ X₂),
    C.comp (R.map (L.map f)) (unit X₁) = C.comp (unit X₂) f
  counit_nat : ∀ {Y₁ Y₂ : D.Obj} (g : D.Hom Y₁ Y₂),
    D.comp (counit Y₂) (L.map (R.map g)) = D.comp g (counit Y₁)
  left_triangle : ∀ X : C.Obj,
    D.comp (counit (L.obj X)) (L.map (unit X)) = D.id (L.obj X)
  right_triangle : ∀ Y : D.Obj,
    C.comp (R.map (counit Y)) (unit (R.obj Y)) = C.id (R.obj Y)

/-- Witness that an adjunction $A \dashv B$ is a reflective localization ($A \circ B \cong \mathrm{id}$). -/
structure IsReflective {C D : Cat.{u}} {A : CatFunctor C D} {B : CatFunctor D C}
    (adj : Adjunction A B) where
  counitInv : ∀ X : D.Obj, D.Hom X (A.obj (B.obj X))
  counit_inv : ∀ X : D.Obj, D.comp (adj.counit X) (counitInv X) = D.id X
  inv_counit : ∀ X : D.Obj, D.comp (counitInv X) (adj.counit X) = D.id (A.obj (B.obj X))

/-- A symmetric monoidal structure on a category `C`: monoidal structure (pentagon and
triangle), braiding (both hexagons), and symmetry ($\beta_{Y,X} \circ \beta_{X,Y} = \mathrm{id}$). -/
structure SymMonoidalStruct (C : Cat.{u}) where
  tensorObj : C.Obj → C.Obj → C.Obj
  tensorMap : ∀ {X₁ X₂ Y₁ Y₂ : C.Obj},
    C.Hom X₁ X₂ → C.Hom Y₁ Y₂ → C.Hom (tensorObj X₁ Y₁) (tensorObj X₂ Y₂)
  tensor_id : ∀ X Y : C.Obj, tensorMap (C.id X) (C.id Y) = C.id (tensorObj X Y)
  tensor_comp : ∀ {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C.Obj}
    (f₂ : C.Hom X₂ X₃) (f₁ : C.Hom X₁ X₂) (g₂ : C.Hom Y₂ Y₃) (g₁ : C.Hom Y₁ Y₂),
    tensorMap (C.comp f₂ f₁) (C.comp g₂ g₁) =
      C.comp (tensorMap f₂ g₂) (tensorMap f₁ g₁)
  unitObj : C.Obj
  assoc : ∀ X Y Z : C.Obj,
    Iso C (tensorObj (tensorObj X Y) Z) (tensorObj X (tensorObj Y Z))
  assoc_nat : ∀ {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : C.Obj}
    (f : C.Hom X₁ X₂) (g : C.Hom Y₁ Y₂) (h : C.Hom Z₁ Z₂),
    C.comp (assoc X₂ Y₂ Z₂).hom (tensorMap (tensorMap f g) h) =
      C.comp (tensorMap f (tensorMap g h)) (assoc X₁ Y₁ Z₁).hom
  leftUnitor : ∀ X : C.Obj, Iso C (tensorObj unitObj X) X
  leftUnitor_nat : ∀ {X₁ X₂ : C.Obj} (f : C.Hom X₁ X₂),
    C.comp (leftUnitor X₂).hom (tensorMap (C.id unitObj) f) =
      C.comp f (leftUnitor X₁).hom
  rightUnitor : ∀ X : C.Obj, Iso C (tensorObj X unitObj) X
  rightUnitor_nat : ∀ {X₁ X₂ : C.Obj} (f : C.Hom X₁ X₂),
    C.comp (rightUnitor X₂).hom (tensorMap f (C.id unitObj)) =
      C.comp f (rightUnitor X₁).hom
  pentagon : ∀ W X Y Z : C.Obj,
    C.comp (tensorMap (C.id W) (assoc X Y Z).hom)
      (C.comp (assoc W (tensorObj X Y) Z).hom
        (tensorMap (assoc W X Y).hom (C.id Z))) =
    C.comp (assoc W X (tensorObj Y Z)).hom (assoc (tensorObj W X) Y Z).hom
  triangle : ∀ X Y : C.Obj,
    C.comp (tensorMap (C.id X) (leftUnitor Y).hom) (assoc X unitObj Y).hom =
      tensorMap (rightUnitor X).hom (C.id Y)
  braiding : ∀ X Y : C.Obj, Iso C (tensorObj X Y) (tensorObj Y X)
  braiding_nat : ∀ {X₁ X₂ Y₁ Y₂ : C.Obj} (f : C.Hom X₁ X₂) (g : C.Hom Y₁ Y₂),
    C.comp (braiding X₂ Y₂).hom (tensorMap f g) =
      C.comp (tensorMap g f) (braiding X₁ Y₁).hom
  hexagon1 : ∀ X Y Z : C.Obj,
    C.comp (assoc Y Z X).hom
      (C.comp (braiding X (tensorObj Y Z)).hom (assoc X Y Z).hom) =
    C.comp (tensorMap (C.id Y) (braiding X Z).hom)
      (C.comp (assoc Y X Z).hom (tensorMap (braiding X Y).hom (C.id Z)))
  hexagon2 : ∀ X Y Z : C.Obj,
    C.comp (assoc Z X Y).inv
      (C.comp (braiding (tensorObj X Y) Z).hom (assoc X Y Z).inv) =
    C.comp (tensorMap (braiding X Z).hom (C.id Y))
      (C.comp (assoc X Z Y).inv (tensorMap (C.id X) (braiding Y Z).hom))
  braiding_symm : ∀ X Y : C.Obj,
    C.comp (braiding Y X).hom (braiding X Y).hom = C.id (tensorObj X Y)

/-- A strong symmetric monoidal functor between symmetric monoidal categories. -/
structure StrongSymMonoidalFunctor {C D : Cat.{u}}
    (M : SymMonoidalStruct C) (N : SymMonoidalStruct D) (F : CatFunctor C D) where
  mulIso : ∀ X Y : C.Obj,
    Iso D (N.tensorObj (F.obj X) (F.obj Y)) (F.obj (M.tensorObj X Y))
  mulIso_nat : ∀ {X₁ X₂ Y₁ Y₂ : C.Obj} (f : C.Hom X₁ X₂) (g : C.Hom Y₁ Y₂),
    D.comp (mulIso X₂ Y₂).hom (N.tensorMap (F.map f) (F.map g)) =
      D.comp (F.map (M.tensorMap f g)) (mulIso X₁ Y₁).hom
  unitIso : Iso D N.unitObj (F.obj M.unitObj)
  assoc_coh : ∀ X Y Z : C.Obj,
    D.comp (F.map (M.assoc X Y Z).hom)
      (D.comp (mulIso (M.tensorObj X Y) Z).hom
        (N.tensorMap (mulIso X Y).hom (D.id (F.obj Z)))) =
    D.comp (mulIso X (M.tensorObj Y Z)).hom
      (D.comp (N.tensorMap (D.id (F.obj X)) (mulIso Y Z).hom)
        (N.assoc (F.obj X) (F.obj Y) (F.obj Z)).hom)
  leftUnitor_coh : ∀ X : C.Obj,
    D.comp (F.map (M.leftUnitor X).hom)
      (D.comp (mulIso M.unitObj X).hom (N.tensorMap unitIso.hom (D.id (F.obj X)))) =
    (N.leftUnitor (F.obj X)).hom
  rightUnitor_coh : ∀ X : C.Obj,
    D.comp (F.map (M.rightUnitor X).hom)
      (D.comp (mulIso X M.unitObj).hom (N.tensorMap (D.id (F.obj X)) unitIso.hom)) =
    (N.rightUnitor (F.obj X)).hom
  braiding_coh : ∀ X Y : C.Obj,
    D.comp (F.map (M.braiding X Y).hom) (mulIso X Y).hom =
      D.comp (mulIso Y X).hom (N.braiding (F.obj X) (F.obj Y)).hom

/-- Day's localization compatibility condition: for all $X, Y \in C$,
$A(\eta_X \otimes \mathrm{id}_Y)$ and $A(\mathrm{id}_X \otimes \eta_Y)$ are isomorphisms in $D$. -/
structure DayCompat {C D : Cat.{u}} (M : SymMonoidalStruct C)
    {A : CatFunctor C D} {B : CatFunctor D C} (adj : Adjunction A B) where
  leftInv : ∀ X Y : C.Obj,
    D.Hom (A.obj (M.tensorObj (B.obj (A.obj X)) Y)) (A.obj (M.tensorObj X Y))
  left_inv_comp : ∀ X Y : C.Obj,
    D.comp (leftInv X Y) (A.map (M.tensorMap (adj.unit X) (C.id Y))) =
      D.id (A.obj (M.tensorObj X Y))
  left_comp_inv : ∀ X Y : C.Obj,
    D.comp (A.map (M.tensorMap (adj.unit X) (C.id Y))) (leftInv X Y) =
      D.id (A.obj (M.tensorObj (B.obj (A.obj X)) Y))
  rightInv : ∀ X Y : C.Obj,
    D.Hom (A.obj (M.tensorObj X (B.obj (A.obj Y)))) (A.obj (M.tensorObj X Y))
  right_inv_comp : ∀ X Y : C.Obj,
    D.comp (rightInv X Y) (A.map (M.tensorMap (C.id X) (adj.unit Y))) =
      D.id (A.obj (M.tensorObj X Y))
  right_comp_inv : ∀ X Y : C.Obj,
    D.comp (A.map (M.tensorMap (C.id X) (adj.unit Y))) (rightInv X Y) =
      D.id (A.obj (M.tensorObj X (B.obj (A.obj Y))))

/-- Tensor-closure condition: the reflective subcategory $B : D \to C$ is closed under
$\otimes_C$ and $\mathbf{1}_C$ ($\eta_{B(X) \otimes B(Y)}$ and $\eta_{\mathbf{1}_C}$ are isomorphisms). -/
structure TensorClosed {C D : Cat.{u}} (M : SymMonoidalStruct C)
    {A : CatFunctor C D} {B : CatFunctor D C} (adj : Adjunction A B) where
  tensorInv : ∀ X Y : D.Obj,
    C.Hom (B.obj (A.obj (M.tensorObj (B.obj X) (B.obj Y)))) (M.tensorObj (B.obj X) (B.obj Y))
  tensor_inv_comp : ∀ X Y : D.Obj,
    C.comp (tensorInv X Y) (adj.unit (M.tensorObj (B.obj X) (B.obj Y))) =
      C.id (M.tensorObj (B.obj X) (B.obj Y))
  tensor_comp_inv : ∀ X Y : D.Obj,
    C.comp (adj.unit (M.tensorObj (B.obj X) (B.obj Y))) (tensorInv X Y) =
      C.id (B.obj (A.obj (M.tensorObj (B.obj X) (B.obj Y))))
  unitInv : C.Hom (B.obj (A.obj M.unitObj)) M.unitObj
  unit_inv_comp : C.comp unitInv (adj.unit M.unitObj) = C.id M.unitObj
  unit_comp_inv : C.comp (adj.unit M.unitObj) unitInv = C.id (B.obj (A.obj M.unitObj))

/-! ## Part 2: Concrete counterexample for a bare retract without compatibility or closure -/

/-- The discrete category on a type $\alpha$. -/
def discreteCat (α : Type) : Cat.{0} where
  Obj := α
  Hom := fun x y => PLift (x = y)
  id := fun _ => PLift.up rfl
  comp := fun g f => PLift.up (f.down.trans g.down)
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

/-- The discrete strict symmetric monoidal structure $(\mathbb{N}, +, 0)$ on `discreteCat Nat`. -/
def natAddSymMon : SymMonoidalStruct (discreteCat Nat) where
  tensorObj := fun (m n : Nat) => Nat.add m n
  tensorMap := fun f g => PLift.up (by rw [f.down, g.down])
  tensor_id := fun _ _ => rfl
  tensor_comp := fun _ _ _ _ => rfl
  unitObj := (0 : Nat)
  assoc := fun m n k =>
    ⟨PLift.up (Nat.add_assoc m n k), PLift.up (Nat.add_assoc m n k).symm, rfl, rfl⟩
  assoc_nat := fun _ _ _ => rfl
  leftUnitor := fun n =>
    ⟨PLift.up (Nat.zero_add n), PLift.up (Nat.zero_add n).symm, rfl, rfl⟩
  leftUnitor_nat := fun _ => rfl
  rightUnitor := fun n =>
    ⟨PLift.up (Nat.add_zero n), PLift.up (Nat.add_zero n).symm, rfl, rfl⟩
  rightUnitor_nat := fun _ => rfl
  pentagon := fun _ _ _ _ => rfl
  triangle := fun _ _ => rfl
  braiding := fun m n =>
    ⟨PLift.up (Nat.add_comm m n), PLift.up (Nat.add_comm n m), rfl, rfl⟩
  braiding_nat := fun _ _ => rfl
  hexagon1 := fun _ _ _ => rfl
  hexagon2 := fun _ _ _ => rfl
  braiding_symm := fun _ _ => rfl

/-- Discrete category on `Fin 3`. -/
def fin3Cat : Cat.{0} := discreteCat (Fin 3)

/-- Non-associative retraction $A : \mathbb{N} \to \mathrm{Fin}\,3$ sending $0, 1, 2 \mapsto 0, 1, 2$,
$3 \mapsto 0$, $4 \mapsto 2$, and $n \ge 5 \mapsto 0$. -/
def retractAObj : Nat → Fin 3
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨2, by decide⟩
  | 3 => ⟨0, by decide⟩
  | 4 => ⟨2, by decide⟩
  | _ => ⟨0, by decide⟩

/-- Retraction functor $A : (\mathbb{N}, +, 0) \to \mathrm{Fin}\,3$. -/
def retractA : CatFunctor (discreteCat Nat) fin3Cat where
  obj := retractAObj
  map := fun h => PLift.up (congrArg retractAObj h.down)
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Section functor $B : \mathrm{Fin}\,3 \to (\mathbb{N}, +, 0)$. -/
def retractB : CatFunctor fin3Cat (discreteCat Nat) where
  obj := fun k => k.val
  map := fun h => PLift.up (congrArg Fin.val h.down)
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Main theorem for mo-428430:
1. **Day's Reflection Theorem (localization compatibility)**: given a reflective localization
   $A \dashv B$ of a symmetric monoidal category $(C, M)$ satisfying `DayCompat`, there exists a
   symmetric monoidal structure $N$ on $D$ with $X \otimes_D Y = A(B(X) \otimes_C B(Y))$,
   $f \otimes_D g = A(B(f) \otimes_C B(g))$, $\mathbf{1}_D = A(\mathbf{1}_C)$, for which
   $A : C \to D$ is a strong symmetric monoidal functor.
2. **Tensor-closure transport**: given a reflective localization $A \dashv B$ of $(C, M)$
   satisfying `TensorClosed`, there exists a symmetric monoidal structure $N$ on $D$ with
   the same induced operation for which $B : D \to C$ is a strong symmetric monoidal functor.
3. **Necessity counterexample**: for the strict retract `retractA ∘ retractB = id` on
   `natAddSymMon`, there is no associator isomorphism on `Fin 3` for the induced operation
   $X \otimes_{\mathcal{D}} Y = A(B(X) + B(Y))$. -/
theorem main :
    (∀ (C D : Cat.{u}) (M : SymMonoidalStruct C)
      (A : CatFunctor C D) (B : CatFunctor D C)
      (adj : Adjunction A B),
      IsReflective adj →
      DayCompat M adj →
      ∃ N : SymMonoidalStruct D,
        (∀ X Y : D.Obj, N.tensorObj X Y = A.obj (M.tensorObj (B.obj X) (B.obj Y))) ∧
        (∀ {X₁ X₂ Y₁ Y₂ : D.Obj} (f : D.Hom X₁ X₂) (g : D.Hom Y₁ Y₂),
          HEq (N.tensorMap f g) (A.map (M.tensorMap (B.map f) (B.map g)))) ∧
        N.unitObj = A.obj M.unitObj ∧
        Nonempty (StrongSymMonoidalFunctor M N A)) ∧
    (∀ (C D : Cat.{u}) (M : SymMonoidalStruct C)
      (A : CatFunctor C D) (B : CatFunctor D C)
      (adj : Adjunction A B),
      IsReflective adj →
      TensorClosed M adj →
      ∃ N : SymMonoidalStruct D,
        (∀ X Y : D.Obj, N.tensorObj X Y = A.obj (M.tensorObj (B.obj X) (B.obj Y))) ∧
        (∀ {X₁ X₂ Y₁ Y₂ : D.Obj} (f : D.Hom X₁ X₂) (g : D.Hom Y₁ Y₂),
          HEq (N.tensorMap f g) (A.map (M.tensorMap (B.map f) (B.map g)))) ∧
        N.unitObj = A.obj M.unitObj ∧
        Nonempty (StrongSymMonoidalFunctor N M B)) ∧
    ((∀ k : Fin 3, retractA.obj (retractB.obj k) = k) ∧
     (∀ {k₁ k₂ : Fin 3} (h : fin3Cat.Hom k₁ k₂),
       HEq (retractA.map (retractB.map h)) h) ∧
     ¬ Nonempty (Iso fin3Cat
       (retractA.obj (natAddSymMon.tensorObj
         (retractB.obj (retractA.obj (natAddSymMon.tensorObj
           (retractB.obj ⟨1, by decide⟩) (retractB.obj ⟨2, by decide⟩))))
         (retractB.obj ⟨2, by decide⟩)))
       (retractA.obj (natAddSymMon.tensorObj
         (retractB.obj ⟨1, by decide⟩)
         (retractB.obj (retractA.obj (natAddSymMon.tensorObj
           (retractB.obj ⟨2, by decide⟩) (retractB.obj ⟨2, by decide⟩)))))))) := by
  sorry

end OMA.S_mo_428430
