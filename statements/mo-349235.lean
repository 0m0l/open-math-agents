import Mathlib.Logic.Basic

/-!
# MathOverflow 349235: Limit of Quotient Stacks

Formalization of the canonical 1-morphism of quotient stacks
$$\Phi : [X/G] \longrightarrow 2\text{-}\!\lim_i [X_i/G]$$
for a projective system $(X_i)_{i \in I}$ of $G$-schemes (or $G$-objects in any category
$\mathcal{C}$, such as $\mathsf{Sch}/k$ over a field $k$ or $\mathsf{Sch}/R$ over any
base ring $R$, answering both Question 1 and Question 2 in full generality) with
$G$-equivariant transition maps and projective limit $X = \lim_i X_i$.

We formalize from first principles:
1. Categories (`Cat`), invertibility (`Inv`), and cofiltered indexing categories (`IsCofiltered`).
2. Presheaves of groups/monoids (`GroupPresheaf`), $G$-actions (`GAction`) on objects via
   their functor of points, $G$-equivariant morphisms (`IsEquivariant`), diagrams of
   $G$-objects (`GDiagram`), and projective limits in $\mathcal{C}$ (`LimitCone`).
3. Quotient stack fiber groupoids `[X/G](T)` (`QuotObj`, `QuotHom`) over any test object `T`
   for any class of $G$-torsors `IsTorsor`, the 2-limit fiber groupoid `(2-lim [X_i/G])(T)`
   (`TwoLimObj`, `TwoLimHom`), and the canonical functor `Φ(T)` (`phiObj`, `phiHom`).

Main theorem (`main`):
1. **Induced $G$-action & Equivalence for Cofiltered Systems (Questions 1 & 2)**:
   For any cofiltered diagram `D` of $G$-objects admitting a projective limit `limD`, there
   is a unique $G$-action `actX : GAction C G limD.pt` making every projection `limD.proj i`
   $G$-equivariant, and for EVERY test object `T` and EVERY torsor class `IsTorsor`, the
   canonical functor `Φ(T) : [X/G](T) → (2-lim [X_i/G])(T)` is faithful, full, and
   essentially surjective (an equivalence of fiber groupoids).
2. **Sharpness of Cofilteredness (Disconnected Counterexample)**:
   On the discrete 2-point category `boolCat` (modeling the product `[X_false/G] × [X_true/G]`),
   if a test object `T` admits two non-isomorphic $G$-torsors mapping equivariantly to
   `X_false` and `X_true`, then `Φ(T)` is NOT essentially surjective.
-/

namespace OMA.S_mo_349235

/-- A category (diagrammatic composition order `comp : Hom X Y → Hom Y Z → Hom X Z`). -/
structure Cat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id Y) = f
  assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

/-- A two-sided inverse witness for a morphism `f` in a category `C`. -/
structure Inv {C : Cat} {X Y : C.Obj} (f : C.Hom X Y) where
  inv : C.Hom Y X
  hom_inv : C.comp f inv = C.id X
  inv_hom : C.comp inv f = C.id Y

/-- A cofiltered indexing category (the indexing shape of a filtered projective system). -/
structure IsCofiltered (I : Cat) : Prop where
  nonempty : Nonempty I.Obj
  span : ∀ i j : I.Obj, ∃ k : I.Obj, Nonempty (I.Hom k i) ∧ Nonempty (I.Hom k j)
  equalize : ∀ {i j : I.Obj} (u v : I.Hom i j),
    ∃ (k : I.Obj) (w : I.Hom k i), I.comp w u = I.comp w v

/-- A presheaf of groups/monoids on `C` (modeling a group scheme `G` via its functor of points). -/
structure GroupPresheaf (C : Cat) where
  val : C.Obj → Type
  one : ∀ U : C.Obj, val U
  mul : ∀ {U : C.Obj}, val U → val U → val U
  res : ∀ {V U : C.Obj}, C.Hom V U → val U → val V

/-- A functorial `G`-action on an object `X : C.Obj` via its functor of points `C.Hom - X`. -/
structure GAction (C : Cat) (G : GroupPresheaf C) (X : C.Obj) where
  act : ∀ {U : C.Obj}, G.val U → C.Hom U X → C.Hom U X
  act_one : ∀ {U : C.Obj} (x : C.Hom U X), act (G.one U) x = x
  act_mul : ∀ {U : C.Obj} (g h : G.val U) (x : C.Hom U X),
    act (G.mul g h) x = act g (act h x)
  act_nat : ∀ {V U : C.Obj} (u : C.Hom V U) (g : G.val U) (x : C.Hom U X),
    C.comp u (act g x) = act (G.res u g) (C.comp u x)

/-- `G`-equivariance of a morphism `f : X → Y` between objects with `G`-actions. -/
abbrev IsEquivariant {C : Cat} {G : GroupPresheaf C} {X Y : C.Obj}
    (actX : GAction C G X) (actY : GAction C G Y) (f : C.Hom X Y) : Prop :=
  ∀ {U : C.Obj} (g : G.val U) (x : C.Hom U X),
    C.comp (actX.act g x) f = actY.act g (C.comp x f)

/-- A diagram of `G`-objects indexed by `I` with `G`-equivariant transition maps. -/
structure GDiagram (I C : Cat) (G : GroupPresheaf C) where
  obj : I.Obj → C.Obj
  act : ∀ i : I.Obj, GAction C G (obj i)
  map : ∀ {i j : I.Obj}, I.Hom i j → C.Hom (obj i) (obj j)
  map_id : ∀ i : I.Obj, map (I.id i) = C.id (obj i)
  map_comp : ∀ {i j k : I.Obj} (u : I.Hom i j) (v : I.Hom j k),
    map (I.comp u v) = C.comp (map u) (map v)
  map_equiv : ∀ {i j : I.Obj} (u : I.Hom i j), IsEquivariant (act i) (act j) (map u)

/-- A projective limit cone `X = lim_i X_i` in `C` for a diagram `D` of `G`-objects. -/
structure LimitCone {I C : Cat} {G : GroupPresheaf C} (D : GDiagram I C G) where
  pt : C.Obj
  proj : ∀ i : I.Obj, C.Hom pt (D.obj i)
  comm : ∀ {i j : I.Obj} (u : I.Hom i j), C.comp (proj i) (D.map u) = proj j
  lift : ∀ {U : C.Obj} (c : ∀ i : I.Obj, C.Hom U (D.obj i)),
    (∀ {i j : I.Obj} (u : I.Hom i j), C.comp (c i) (D.map u) = c j) →
    C.Hom U pt
  lift_proj : ∀ {U : C.Obj} (c : ∀ i : I.Obj, C.Hom U (D.obj i))
    (hc : ∀ {i j : I.Obj} (u : I.Hom i j), C.comp (c i) (D.map u) = c j) (i : I.Obj),
    C.comp (lift c hc) (proj i) = c i
  lift_unique : ∀ {U : C.Obj} (f₁ f₂ : C.Hom U pt),
    (∀ i : I.Obj, C.comp f₁ (proj i) = C.comp f₂ (proj i)) → f₁ = f₂

/-- A `G`-torsor over a test object `T : C.Obj` relative to a torsor predicate `IsTorsor`. -/
structure GTorsor {C : Cat} {G : GroupPresheaf C} {T : C.Obj}
    (IsTorsor : ∀ (P : C.Obj), GAction C G P → C.Hom P T → Prop) where
  P : C.Obj
  act : GAction C G P
  struc : C.Hom P T
  isTorsor : IsTorsor P act struc

/-- An isomorphism of `G`-torsors over `T`. -/
structure TorsorIso {C : Cat} {G : GroupPresheaf C} {T : C.Obj}
    {IsTorsor : ∀ (P : C.Obj), GAction C G P → C.Hom P T → Prop}
    (P₁ P₂ : GTorsor IsTorsor) where
  hom : C.Hom P₁.P P₂.P
  inv : Inv hom
  over : C.comp hom P₂.struc = P₁.struc
  equiv : IsEquivariant P₁.act P₂.act hom

/-- An object of the quotient stack fiber groupoid `[X/G](T)`: a `G`-torsor `P → T`
    together with a `G`-equivariant morphism `map : P → X`. -/
structure QuotObj {C : Cat} {G : GroupPresheaf C} {T : C.Obj}
    (IsTorsor : ∀ (P : C.Obj), GAction C G P → C.Hom P T → Prop)
    {X : C.Obj} (actX : GAction C G X) where
  torsor : GTorsor IsTorsor
  map : C.Hom torsor.P X
  map_equiv : IsEquivariant torsor.act actX map

/-- A morphism in the quotient stack fiber groupoid `[X/G](T)`. -/
structure QuotHom {C : Cat} {G : GroupPresheaf C} {T : C.Obj}
    {IsTorsor : ∀ (P : C.Obj), GAction C G P → C.Hom P T → Prop}
    {X : C.Obj} {actX : GAction C G X} (A B : QuotObj IsTorsor actX) where
  iso : TorsorIso A.torsor B.torsor
  comm : C.comp iso.hom B.map = A.map

/-- An object of the 2-limit fiber groupoid `(2-lim_i [X_i/G])(T)`:
    a family `(P_i, f_i) ∈ [X_i/G](T)` with compatible torsor isomorphisms `trans u : P_i ≅ P_j`
    satisfying the cocycle condition. -/
structure TwoLimObj {I C : Cat} {G : GroupPresheaf C} {T : C.Obj}
    (IsTorsor : ∀ (P : C.Obj), GAction C G P → C.Hom P T → Prop)
    (D : GDiagram I C G) where
  obj : ∀ i : I.Obj, QuotObj IsTorsor (D.act i)
  trans : ∀ {i j : I.Obj}, I.Hom i j → TorsorIso (obj i).torsor (obj j).torsor
  trans_map : ∀ {i j : I.Obj} (u : I.Hom i j),
    C.comp (trans u).hom (obj j).map = C.comp (obj i).map (D.map u)
  trans_id : ∀ i : I.Obj, (trans (I.id i)).hom = C.id (obj i).torsor.P
  trans_comp : ∀ {i j k : I.Obj} (u : I.Hom i j) (v : I.Hom j k),
    (trans (I.comp u v)).hom = C.comp (trans u).hom (trans v).hom

/-- A morphism in the 2-limit fiber groupoid `(2-lim_i [X_i/G])(T)`. -/
structure TwoLimHom {I C : Cat} {G : GroupPresheaf C} {T : C.Obj}
    {IsTorsor : ∀ (P : C.Obj), GAction C G P → C.Hom P T → Prop}
    {D : GDiagram I C G} (A B : TwoLimObj IsTorsor D) where
  comp : ∀ i : I.Obj, QuotHom (A.obj i) (B.obj i)
  compat : ∀ {i j : I.Obj} (u : I.Hom i j),
    C.comp (comp i).iso.hom (B.trans u).hom = C.comp (A.trans u).hom (comp j).iso.hom

/-- Object action of the canonical functor `Φ(T) : [X/G](T) → (2-lim_i [X_i/G])(T)`. -/
def phiObj {I C : Cat} {G : GroupPresheaf C} {T : C.Obj}
    {IsTorsor : ∀ (P : C.Obj), GAction C G P → C.Hom P T → Prop}
    {D : GDiagram I C G} (limD : LimitCone D)
    (actX : GAction C G limD.pt)
    (hproj : ∀ i : I.Obj, IsEquivariant actX (D.act i) (limD.proj i))
    (A : QuotObj IsTorsor actX) : TwoLimObj IsTorsor D where
  obj := fun i => {
    torsor := A.torsor
    map := C.comp A.map (limD.proj i)
    map_equiv := fun g x => by
      rw [← C.assoc, A.map_equiv g x, hproj i g (C.comp x A.map), C.assoc]
  }
  trans := fun _ => {
    hom := C.id A.torsor.P
    inv := { inv := C.id A.torsor.P, hom_inv := C.id_comp _, inv_hom := C.id_comp _ }
    over := C.id_comp _
    equiv := fun g x => by rw [C.comp_id, C.comp_id]
  }
  trans_map := fun u => by
    rw [C.id_comp, C.assoc, limD.comm u]
  trans_id := fun _ => rfl
  trans_comp := fun _ _ => (C.id_comp _).symm

/-- Morphism action of the canonical functor `Φ(T) : [X/G](T) → (2-lim_i [X_i/G])(T)`. -/
def phiHom {I C : Cat} {G : GroupPresheaf C} {T : C.Obj}
    {IsTorsor : ∀ (P : C.Obj), GAction C G P → C.Hom P T → Prop}
    {D : GDiagram I C G} (limD : LimitCone D)
    (actX : GAction C G limD.pt)
    (hproj : ∀ i : I.Obj, IsEquivariant actX (D.act i) (limD.proj i))
    {A B : QuotObj IsTorsor actX} (α : QuotHom A B) :
    TwoLimHom (phiObj limD actX hproj A) (phiObj limD actX hproj B) where
  comp := fun i => {
    iso := α.iso
    comm := by
      change C.comp α.iso.hom (C.comp B.map (limD.proj i)) = C.comp A.map (limD.proj i)
      rw [← C.assoc, α.comm]
  }
  compat := fun _ => by
    change C.comp α.iso.hom (C.id B.torsor.P) = C.comp (C.id A.torsor.P) α.iso.hom
    rw [C.comp_id, C.id_comp]

/-- The discrete 2-point category (indexing the product `[X_false/G] × [X_true/G]`). -/
def boolCat : Cat where
  Obj := Bool
  Hom := fun a b => PLift (a = b)
  id := fun _ => ⟨rfl⟩
  comp := fun h₁ h₂ => ⟨h₁.down.trans h₂.down⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

/-- **Main Theorem (MathOverflow 349235)**:
    1. **Induced $G$-action & Equivalence for Cofiltered Systems (Questions 1 & 2)**:
       For any category `C`, any group presheaf `G`, any cofiltered indexing category `I`,
       and any diagram `D : GDiagram I C G` admitting a projective limit `limD : LimitCone D`:
       there exists a unique `G`-action `actX : GAction C G limD.pt` making every projection
       `limD.proj i` `G`-equivariant, such that for EVERY test object `T` and EVERY torsor
       class `IsTorsor`, the canonical functor `Φ(T) : [X/G](T) → (2-lim_i [X_i/G])(T)` is:
       - faithful,
       - full, and
       - essentially surjective (an equivalence of fiber groupoids).
    2. **Sharpness of Cofilteredness (Disconnected Counterexample)**:
       For the discrete 2-point diagram `D : GDiagram boolCat C G` with limit `limD`,
       if a test object `T` admits objects `A₀ ∈ [D(false)/G](T)` and `A₁ ∈ [D(true)/G](T)`
       whose underlying `G`-torsors are NOT isomorphic, then `Φ(T)` is NOT essentially surjective. -/
theorem main :
    (∀ (I C : Cat) (G : GroupPresheaf C) (D : GDiagram I C G) (limD : LimitCone D),
      IsCofiltered I →
      ∃ (actX : GAction C G limD.pt)
        (hproj : ∀ i : I.Obj, IsEquivariant actX (D.act i) (limD.proj i)),
        (∀ (actX' : GAction C G limD.pt),
          (∀ i : I.Obj, IsEquivariant actX' (D.act i) (limD.proj i)) →
          ∀ {U : C.Obj} (g : G.val U) (x : C.Hom U limD.pt),
            actX.act g x = actX'.act g x) ∧
        (∀ (T : C.Obj) (IsTorsor : ∀ (P : C.Obj), GAction C G P → C.Hom P T → Prop),
          (∀ (A B : QuotObj IsTorsor actX) (α β : QuotHom A B),
            (∀ i : I.Obj,
              ((phiHom limD actX hproj α).comp i).iso.hom =
                ((phiHom limD actX hproj β).comp i).iso.hom) →
            α.iso.hom = β.iso.hom) ∧
          (∀ (A B : QuotObj IsTorsor actX)
             (β : TwoLimHom (phiObj limD actX hproj A) (phiObj limD actX hproj B)),
            ∃ α : QuotHom A B,
              ∀ i : I.Obj,
                ((phiHom limD actX hproj α).comp i).iso.hom = (β.comp i).iso.hom) ∧
          (∀ Y : TwoLimObj IsTorsor D,
            ∃ A : QuotObj IsTorsor actX,
              Nonempty (TwoLimHom (phiObj limD actX hproj A) Y)))) ∧
    (∀ (C : Cat) (G : GroupPresheaf C) (D : GDiagram boolCat C G) (limD : LimitCone D)
       (actX : GAction C G limD.pt)
       (hproj : ∀ i : Bool, IsEquivariant actX (D.act i) (limD.proj i))
       (T : C.Obj) (IsTorsor : ∀ (P : C.Obj), GAction C G P → C.Hom P T → Prop)
       (A₀ : QuotObj IsTorsor (D.act false)) (A₁ : QuotObj IsTorsor (D.act true)),
      (¬ Nonempty (TorsorIso A₀.torsor A₁.torsor)) →
      ∃ Y : TwoLimObj IsTorsor D,
        ∀ A : QuotObj IsTorsor actX, ¬ Nonempty (TwoLimHom (phiObj limD actX hproj A) Y)) := by
  sorry

end OMA.S_mo_349235
