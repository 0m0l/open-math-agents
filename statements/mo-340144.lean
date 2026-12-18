import Mathlib.Logic.Equiv.Defs

/-!
# Categorical Analogue of Openness and Dense-Open Intersections (MO 340144)

Formalizes MathOverflow question 340144 (*What is the categorical analogue of openness?*):
1. For any small category `C` and class of objects `U : C.Obj → Prop`, we define:
   - `ColimClosure C U`: the inductive colimit-closure of `U` in `C`;
   - `IsDense C U`: `C` has *enough `U`* (`∀ X, ColimClosure C U X`);
   - `IsColimOpen C V`: the categorical analogue of openness — whenever an object `X`
     in `V` is the colimit of a small diagram `D : I → C`, the full subdiagram `D|_V`
     restricted to vertices in `V` still has `X` as its colimit.
2. **Topological & Baire-type theorems**:
   - `IsColimOpen` contains `⊤` (`True`) and `⊥` (`False`), and is closed under finite
     intersections `U ∩ V`.
   - **Dense-Open Intersection Theorem**: if `IsDense C U`, `IsDense C V`, and
     `IsColimOpen C V`, then `IsDense C (U ∩ V)` (and if both are open, `U ∩ V` is
     both dense and open).
   - **Poset specialization**: in any poset category `posetCat P`, every downward-closed
     predicate is `IsColimOpen`.
3. **Positive non-degenerate witness (`bool3Cat`)**: two distinct proper dense open
   classes `U_bool3`, `V_bool3` in the 3-cube poset category whose intersection is still
   dense and open.
4. **Negative / non-open dense witness (`finSetCat`, matching the 5- vs 6-dimensional
   example in MO 340144)**: in the category `finSetCat` of finite sets, the classes
   `n = 5` and `n = 6` are both dense (`IsDense`), yet their intersection is empty and
   not dense, proving that neither `n = 5` nor `n = 6` is `IsColimOpen`.
-/

namespace OMA.S_mo_340144

/-! ## Section 1: Small Categories, Diagrams, Cocones, and Colimits -/

/-- A small category with objects and hom-sets in `Type`. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- A diagram (functor) `D : I → C` between small categories. -/
structure Diagram (I C : SmallCat) where
  obj : I.Obj → C.Obj
  map : ∀ {i j : I.Obj}, I.Hom i j → C.Hom (obj i) (obj j)
  map_id : ∀ i : I.Obj, map (I.id i) = C.id (obj i)
  map_comp : ∀ {i j k : I.Obj} (g : I.Hom j k) (f : I.Hom i j),
    map (I.comp g f) = C.comp (map g) (map f)

/-- A cocone under a diagram `D : I → C` with apex `X : C.Obj`. -/
structure Cocone {I C : SmallCat} (D : Diagram I C) (X : C.Obj) where
  leg : ∀ i : I.Obj, C.Hom (D.obj i) X
  comm : ∀ {i j : I.Obj} (f : I.Hom i j), C.comp (leg j) (D.map f) = leg i

/-- Universal property of a colimit cocone `c : Cocone D X`. -/
def IsColimitCocone {I C : SmallCat} {D : Diagram I C} {X : C.Obj} (c : Cocone D X) : Prop :=
  ∀ (Y : C.Obj) (d : Cocone D Y),
    ∃! (u : C.Hom X Y), ∀ i : I.Obj, C.comp u (c.leg i) = d.leg i

/-- `X` is a colimit of the diagram `D : I → C`. -/
def IsColimit {I C : SmallCat} (D : Diagram I C) (X : C.Obj) : Prop :=
  ∃ c : Cocone D X, IsColimitCocone c

/-! ## Section 2: Restricted Subdiagrams, Colimit-Closure, Density, and Openness -/

/-- Full subcategory of `I` on vertices satisfying `P : I.Obj → Prop`. -/
def fullSubcat (I : SmallCat) (P : I.Obj → Prop) : SmallCat where
  Obj := { i : I.Obj // P i }
  Hom a b := I.Hom a.1 b.1
  id a := I.id a.1
  comp g f := I.comp g f
  id_comp f := I.id_comp f
  comp_id f := I.comp_id f
  comp_assoc h g f := I.comp_assoc h g f

/-- Restriction of a diagram `D : I → C` to the full subdiagram whose vertices lie in `V`. -/
def restrictDiagram {I C : SmallCat} (D : Diagram I C) (V : C.Obj → Prop) :
    Diagram (fullSubcat I (fun i => V (D.obj i))) C where
  obj a := D.obj a.1
  map f := D.map f
  map_id a := D.map_id a.1
  map_comp g f := D.map_comp g f

/-- The inductive colimit-closure of a class of objects `U : C.Obj → Prop`. -/
inductive ColimClosure (C : SmallCat) (U : C.Obj → Prop) : C.Obj → Prop
  | base {X : C.Obj} : U X → ColimClosure C U X
  | colim {I : SmallCat} (D : Diagram I C) {X : C.Obj} :
      (∀ i : I.Obj, ColimClosure C U (D.obj i)) →
      IsColimit D X →
      ColimClosure C U X

/-- `C` has *enough `U`* (`U` is colimit-dense in `C`). -/
def IsDense (C : SmallCat) (U : C.Obj → Prop) : Prop :=
  ∀ X : C.Obj, ColimClosure C U X

/-- Categorical analogue of openness: whenever `X ∈ V` is a colimit of a small diagram `D`,
    `X` is already the colimit of the restricted subdiagram `D|_V` on vertices in `V`. -/
def IsColimOpen (C : SmallCat) (V : C.Obj → Prop) : Prop :=
  ∀ (I : SmallCat) (D : Diagram I C) (X : C.Obj),
    IsColimit D X → V X → IsColimit (restrictDiagram D V) X

/-! ## Section 3: Poset Categories and Positive Witness (`bool3Cat`) -/

/-- A small poset (partial order) packaged as data. -/
structure SmallPoset where
  Elem : Type
  le : Elem → Elem → Prop
  le_refl : ∀ x, le x x
  le_trans : ∀ {x y z}, le x y → le y z → le x z
  le_antisymm : ∀ {x y}, le x y → le y x → x = y

/-- The thin category associated to a small poset. -/
def posetCat (P : SmallPoset) : SmallCat where
  Obj := P.Elem
  Hom x y := PLift (P.le x y)
  id x := PLift.up (P.le_refl x)
  comp g f := PLift.up (P.le_trans f.down g.down)
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- Downward-closed subset (Alexandrov-open for the opposite order) of a poset. -/
def IsDownwardClosed (P : SmallPoset) (V : P.Elem → Prop) : Prop :=
  ∀ x y : P.Elem, P.le y x → V x → V y

/-- The 3-bit Boolean cube poset `Bool × Bool × Bool`. -/
def bool3Poset : SmallPoset where
  Elem := Bool × Bool × Bool
  le a b := (a.1 = true → b.1 = true) ∧ (a.2.1 = true → b.2.1 = true) ∧ (a.2.2 = true → b.2.2 = true)
  le_refl _ := ⟨id, id, id⟩
  le_trans h1 h2 := ⟨fun h => h2.1 (h1.1 h), fun h => h2.2.1 (h1.2.1 h), fun h => h2.2.2 (h1.2.2 h)⟩
  le_antisymm {a b} h1 h2 := by
    rcases a with ⟨a1, a2, a3⟩
    rcases b with ⟨b1, b2, b3⟩
    dsimp only at h1 h2
    have e1 : a1 = b1 := by cases a1 <;> cases b1 <;> simp_all
    have e2 : a2 = b2 := by cases a2 <;> cases b2 <;> simp_all
    have e3 : a3 = b3 := by cases a3 <;> cases b3 <;> simp_all
    rw [e1, e2, e3]

/-- Category of the 3-bit Boolean cube. -/
def bool3Cat : SmallCat := posetCat bool3Poset

/-- First proper dense open class in `bool3Cat`: avoids `(true, true, false)` and `(true, true, true)`. -/
def bool3OpenU (x : bool3Cat.Obj) : Prop :=
  ¬ (x.1 = true ∧ x.2.1 = true)

/-- Second proper dense open class in `bool3Cat`: avoids `(false, true, true)` and `(true, true, true)`. -/
def bool3OpenV (x : bool3Cat.Obj) : Prop :=
  ¬ (x.2.1 = true ∧ x.2.2 = true)

/-! ## Section 4: Finite-Set Category and Negative Witness (`5` vs `6`) -/

/-- The skeleton category of finite sets (`Obj := Nat`, `Hom n m := Fin n → Fin m`). -/
def finSetCat : SmallCat where
  Obj := Nat
  Hom n m := Fin n → Fin m
  id _ := id
  comp g f := g ∘ f
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-! ## Section 5: Main Theorem -/

/--
Main theorem for MO 340144 (*What is the categorical analogue of openness?*):
1. **Closure properties of `IsColimOpen`**: `⊤` (`True`) and `⊥` (`False`) are colimit-open,
   and the intersection of two colimit-open classes is colimit-open.
2. **Categorical Dense-Open Intersection (Baire) Theorem**: if `U` and `V` are dense in `C`
   and `V` is colimit-open, then `U ∩ V` is dense in `C` (and if `U` is also colimit-open,
   then `U ∩ V` is both dense and colimit-open).
3. **Poset characterization**: in every poset category `posetCat P`, every downward-closed
   class is colimit-open.
4. **Positive non-degenerate witness (`bool3Cat`)**: `bool3OpenU` and `bool3OpenV` are two
   distinct proper dense colimit-open classes whose intersection is dense and colimit-open.
5. **Negative / non-open dense witness (`finSetCat`, `5` vs `6`)**: in `finSetCat`, the
   classes `n = 5` and `n = 6` are both dense (`IsDense`), their intersection is not dense,
   and neither class is `IsColimOpen`.
-/
theorem main :
    (∀ C : SmallCat, IsColimOpen C (fun _ => True) ∧ IsColimOpen C (fun _ => False)) ∧
    (∀ (C : SmallCat) (U V : C.Obj → Prop),
      IsColimOpen C U → IsColimOpen C V → IsColimOpen C (fun x => U x ∧ V x)) ∧
    (∀ (C : SmallCat) (U V : C.Obj → Prop),
      IsDense C U → IsDense C V → IsColimOpen C V → IsDense C (fun x => U x ∧ V x)) ∧
    (∀ (P : SmallPoset) (V : P.Elem → Prop),
      IsDownwardClosed P V → IsColimOpen (posetCat P) V) ∧
    (bool3OpenU ≠ bool3OpenV ∧
      (∃ x, ¬ bool3OpenU x) ∧ (∃ x, ¬ bool3OpenV x) ∧
      IsDense bool3Cat bool3OpenU ∧ IsColimOpen bool3Cat bool3OpenU ∧
      IsDense bool3Cat bool3OpenV ∧ IsColimOpen bool3Cat bool3OpenV ∧
      IsDense bool3Cat (fun x => bool3OpenU x ∧ bool3OpenV x) ∧
      IsColimOpen bool3Cat (fun x => bool3OpenU x ∧ bool3OpenV x)) ∧
    (IsDense finSetCat (fun (n : Nat) => n = 5) ∧
      IsDense finSetCat (fun (n : Nat) => n = 6) ∧
      ¬ IsDense finSetCat (fun (n : Nat) => n = 5 ∧ n = 6) ∧
      ¬ IsColimOpen finSetCat (fun (n : Nat) => n = 5) ∧
      ¬ IsColimOpen finSetCat (fun (n : Nat) => n = 6)) := by
  sorry

end OMA.S_mo_340144
