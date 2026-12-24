import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow 140747 — Fibration and Cofibration Properties of the Object Functor for Groupoid Objects

This file formalizes the mathematical content of MathOverflow 140747
(Ronnie Brown; cf. Jacob Lurie's answer to MO 140639 and P. J. Higgins,
*Categories and Groupoids*):

> For an $(\infty,1)$-topos $\mathcal{C}$, is the object functor
> $\mathrm{Ob} : \mathbf{Gpd}(\mathcal{C}) \to \mathcal{C}$ both a fibration
> and a cofibration (opfibration)?

Under Lurie's equivalence $\mathbf{Gpd}(\mathcal{C}) \simeq \mathbf{EffEpi}(\mathcal{C})$
between groupoid objects and effective epimorphisms in an $(\infty,1)$-topos,
the object functor corresponds to the domain functor
$\mathrm{dom} : \mathrm{Arr}_E(\mathcal{C}) \to \mathcal{C}$ restricted to the left
class $E$ of the orthogonal factorization system `(EffEpi, Mono)`:
1. **OFS Fibration (Cartesian lifts)**: For any category $\mathcal{C}$ with an orthogonal
   factorization system `(E, M)`, $\mathrm{dom} : \mathrm{Arr}_E(\mathcal{C}) \to \mathcal{C}$
   is a Cartesian fibration via `(E, M)`-factorization of $p \circ f$.
2. **OFS Cofibration / Opfibration (coCartesian lifts) & Group-Object Reflection**:
   Whenever $\mathcal{C}$ has pushouts, $E$ is closed under pushouts,
   $\mathrm{dom} : \mathrm{Arr}_E(\mathcal{C}) \to \mathcal{C}$ is a coCartesian opfibration
   via pushout $X' \to Y \amalg_X X'$, and when $\mathcal{C}$ has a terminal object $\mathbf{1}$,
   pushout along $!_X : X \to \mathbf{1}$ gives the reflector onto group objects
   $\mathbf{1} \twoheadrightarrow Y \amalg_X \mathbf{1}$.
3. **1-Categorical Groupoid Fibration**: For small groupoids in `Type`,
   $\mathrm{Ob} : \mathbf{Gpd} \to \mathbf{Type}$ is a Cartesian fibration via the
   pullback groupoid $f^* G$.
4. **1-Categorical Groupoid Cofibration / Opfibration (Higgins' Universal Groupoid)**:
   For small groupoids in `Type`, $\mathrm{Ob} : \mathbf{Gpd} \to \mathbf{Type}$ is a
   coCartesian opfibration via Higgins' universal groupoid $U_f(G) = f_*(G)$,
   constructed constructively using formal paths (natural-number recursion) and quotients.
5. **Positive Witness**: Pushing forward the indiscrete interval groupoid $\mathbf{I}$
   along $\mathrm{Bool} \to \mathrm{PUnit}$ yields a one-object groupoid (group) whose
   canonical generator has infinite order ($\mathbb{Z}$).
6. **Negative Witness**: Restricting the domain functor on `Type` to the right class
   `Mono` (injective maps) fails to be a Cartesian fibration, demonstrating that the
   left class `E` of the factorization system is essential.
-/

namespace OMA.S_mo_140747

/-! ### 1. Categories, Pushouts, and Orthogonal Factorization Systems -/

/-- A small category with `Type` objects and `Type` morphisms. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- A unique diagonal lifting condition for `e : A → B` against `m : X → Y`. -/
def HasUniqueLift (C : SmallCat) {A B X Y : C.Obj}
    (e : C.Hom A B) (m : C.Hom X Y) : Prop :=
  ∀ (u : C.Hom A X) (v : C.Hom B Y),
    C.comp m u = C.comp v e →
    ∃ d : C.Hom B X,
      C.comp d e = u ∧ C.comp m d = v ∧
      ∀ d' : C.Hom B X, C.comp d' e = u → C.comp m d' = v → d' = d

/-- An orthogonal factorization system `(isE, isM)` on a category `C`. -/
structure OFS (C : SmallCat) where
  isE : ∀ {X Y : C.Obj}, C.Hom X Y → Prop
  isM : ∀ {X Y : C.Obj}, C.Hom X Y → Prop
  orth : ∀ {A B X Y : C.Obj} {e : C.Hom A B} {m : C.Hom X Y},
    isE e → isM m → HasUniqueLift C e m
  left_saturated : ∀ {A B : C.Obj} (e : C.Hom A B),
    (∀ {X Y : C.Obj} (m : C.Hom X Y), isM m → HasUniqueLift C e m) → isE e
  factor : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    ∃ (I : C.Obj) (e : C.Hom X I) (m : C.Hom I Y),
      isE e ∧ isM m ∧ C.comp m e = f

/-- A pushout of a span `Y ←p— X —f→ X'` in `C`. -/
structure Pushout (C : SmallCat) {X Y X' : C.Obj}
    (p : C.Hom X Y) (f : C.Hom X X') where
  apex : C.Obj
  inl : C.Hom Y apex
  inr : C.Hom X' apex
  comm : C.comp inl p = C.comp inr f
  univ : ∀ {Z : C.Obj} (a : C.Hom Y Z) (b : C.Hom X' Z),
    C.comp a p = C.comp b f →
    ∃ w : C.Hom apex Z,
      C.comp w inl = a ∧ C.comp w inr = b ∧
      ∀ w' : C.Hom apex Z, C.comp w' inl = a → C.comp w' inr = b → w' = w

/-- A category `C` has all pushouts (as a proposition of existence). -/
def HasPushouts (C : SmallCat) : Prop :=
  ∀ {X Y X' : C.Obj} (p : C.Hom X Y) (f : C.Hom X X'),
    Nonempty (Pushout C p f)

/-- A terminal object in `C`. -/
structure TerminalObj (C : SmallCat) where
  one : C.Obj
  bang : ∀ X : C.Obj, C.Hom X one
  uniq : ∀ {X : C.Obj} (f : C.Hom X one), f = bang X

/-! ### 2. Arrow Subcategory `Arr_P(C)` and Cartesian / coCartesian Lifts -/

/-- An object of the full subcategory of `Arr(C)` spanned by a class `P` of morphisms. -/
structure ArrObj (C : SmallCat) (P : ∀ {X Y : C.Obj}, C.Hom X Y → Prop) where
  dom : C.Obj
  cod : C.Obj
  mor : C.Hom dom cod
  mem : P mor

/-- A morphism in `Arr_P(C)` from `p` to `q` is a commuting square `(u, v)`. -/
structure ArrHom (C : SmallCat) {P : ∀ {X Y : C.Obj}, C.Hom X Y → Prop}
    (p q : ArrObj C P) where
  top : C.Hom p.dom q.dom
  bot : C.Hom p.cod q.cod
  comm : C.comp q.mor top = C.comp bot p.mor

/-- A morphism `(f, m) : p' → p` in `Arr_P(C)` is Cartesian over `dom` if every
    square `(u, v) : q → p` with a domain factorization `u = f ∘ h` admits a unique
    codomain lift `w : q.cod → p'.cod` completing the factorization in `Arr_P(C)`. -/
def IsCartesianArr (C : SmallCat) {P : ∀ {X Y : C.Obj}, C.Hom X Y → Prop}
    {p' p : ArrObj C P} (φ : ArrHom C p' p) : Prop :=
  ∀ (q : ArrObj C P) (ψ : ArrHom C q p) (h : C.Hom q.dom p'.dom),
    C.comp φ.top h = ψ.top →
    ∃ w : C.Hom q.cod p'.cod,
      C.comp p'.mor h = C.comp w q.mor ∧
      C.comp φ.bot w = ψ.bot ∧
      ∀ w' : C.Hom q.cod p'.cod,
        C.comp p'.mor h = C.comp w' q.mor →
        C.comp φ.bot w' = ψ.bot →
        w' = w

/-- The domain functor `dom : Arr_P(C) → C` is a Cartesian fibration. -/
def IsDomFibration (C : SmallCat) (P : ∀ {X Y : C.Obj}, C.Hom X Y → Prop) : Prop :=
  ∀ (p : ArrObj C P) (X' : C.Obj) (f : C.Hom X' p.dom),
    ∃ (p' : ArrObj C P) (hdom : p'.dom = X') (φ : ArrHom C p' p),
      φ.top = hdom ▸ f ∧ IsCartesianArr C φ

/-- A morphism `(f, g) : p → p'` in `Arr_P(C)` is coCartesian over `dom` if every
    square `(u, v) : p → q` with a domain factorization `u = h ∘ f` admits a unique
    codomain extension `w : p'.cod → q.cod` completing the factorization in `Arr_P(C)`. -/
def IsCoCartesianArr (C : SmallCat) {P : ∀ {X Y : C.Obj}, C.Hom X Y → Prop}
    {p p' : ArrObj C P} (φ : ArrHom C p p') : Prop :=
  ∀ (q : ArrObj C P) (ψ : ArrHom C p q) (h : C.Hom p'.dom q.dom),
    C.comp h φ.top = ψ.top →
    ∃ w : C.Hom p'.cod q.cod,
      C.comp q.mor h = C.comp w p'.mor ∧
      C.comp w φ.bot = ψ.bot ∧
      ∀ w' : C.Hom p'.cod q.cod,
        C.comp q.mor h = C.comp w' p'.mor →
        C.comp w' φ.bot = ψ.bot →
        w' = w

/-- The domain functor `dom : Arr_P(C) → C` is a coCartesian opfibration (cofibration). -/
def IsDomOpfibration (C : SmallCat) (P : ∀ {X Y : C.Obj}, C.Hom X Y → Prop) : Prop :=
  ∀ (p : ArrObj C P) (X' : C.Obj) (f : C.Hom p.dom X'),
    ∃ (p' : ArrObj C P) (hdom : p'.dom = X') (φ : ArrHom C p p'),
      φ.top = hdom ▸ f ∧ IsCoCartesianArr C φ

/-- Group-object reflection property in `Arr_E(C)` (Lurie MO 140639):
    every `p : X → Y` in `E` admits a universal arrow in `Arr_E(C)` to an object
    with terminal domain `1 → Y'`. -/
def HasGroupObjectReflection (C : SmallCat) (T : TerminalObj C)
    (P : ∀ {X Y : C.Obj}, C.Hom X Y → Prop) : Prop :=
  ∀ (p : ArrObj C P),
    ∃ (gObj : ArrObj C P) (hdom : gObj.dom = T.one) (η : ArrHom C p gObj),
      ∀ (q : ArrObj C P) (hq : q.dom = T.one) (ψ : ArrHom C p q),
        ∃ w : C.Hom gObj.cod q.cod,
          C.comp q.mor (hdom ▸ hq ▸ C.id T.one) = C.comp w gObj.mor ∧
          C.comp w η.bot = ψ.bot ∧
          ∀ w' : C.Hom gObj.cod q.cod,
            C.comp q.mor (hdom ▸ hq ▸ C.id T.one) = C.comp w' gObj.mor →
            C.comp w' η.bot = ψ.bot →
            w' = w

/-! ### 3. Small Groupoids and Functors over Fixed Object Maps -/

/-- A small groupoid with `Type` objects and `Type` morphisms. -/
structure SmallGpd where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ a : Obj, Hom a a
  comp : ∀ {a b c : Obj}, Hom b c → Hom a b → Hom a c
  inv : ∀ {a b : Obj}, Hom a b → Hom b a
  id_comp : ∀ {a b : Obj} (f : Hom a b), comp (id b) f = f
  comp_id : ∀ {a b : Obj} (f : Hom a b), comp f (id a) = f
  comp_assoc : ∀ {a b c d : Obj} (h : Hom c d) (g : Hom b c) (f : Hom a b),
    comp (comp h g) f = comp h (comp g f)
  inv_comp : ∀ {a b : Obj} (f : Hom a b), comp (inv f) f = id a
  comp_inv : ∀ {a b : Obj} (f : Hom a b), comp f (inv f) = id b

/-- A groupoid functor `G → H` lying strictly over a fixed object map `u : G.Obj → H.Obj`. -/
structure GpdHomOver (G H : SmallGpd) (u : G.Obj → H.Obj) where
  onHom : ∀ {a b : G.Obj}, G.Hom a b → H.Hom (u a) (u b)
  map_id : ∀ a : G.Obj, onHom (G.id a) = H.id (u a)
  map_comp : ∀ {a b c : G.Obj} (g : G.Hom b c) (f : G.Hom a b),
    onHom (G.comp g f) = H.comp (onHom g) (onHom f)

/-- Composition of groupoid functors over `v : H.Obj → K.Obj` and `u : G.Obj → H.Obj`. -/
def GpdHomOver.comp {G H K : SmallGpd} {u : G.Obj → H.Obj} {v : H.Obj → K.Obj}
    (ψ : GpdHomOver H K v) (φ : GpdHomOver G H u) : GpdHomOver G K (fun x => v (u x)) where
  onHom f := ψ.onHom (φ.onHom f)
  map_id a := by rw [φ.map_id, ψ.map_id]
  map_comp g f := by rw [φ.map_comp, ψ.map_comp]

/-! ### 4. Pullback Groupoid `f^* G` (Cartesian Lift) and Higgins' Groupoid `f_* G` (coCartesian Lift) -/

/-- The pullback (induced) groupoid `f^* G` along `f : X → G.Obj`. -/
def pullbackGpd {X : Type} (G : SmallGpd) (f : X → G.Obj) : SmallGpd where
  Obj := X
  Hom x y := G.Hom (f x) (f y)
  id x := G.id (f x)
  comp g m := G.comp g m
  inv m := G.inv m
  id_comp := G.id_comp
  comp_id := G.comp_id
  comp_assoc := G.comp_assoc
  inv_comp := G.inv_comp
  comp_inv := G.comp_inv

/-- Canonical Cartesian projection `f^* G → G` over `f`. -/
def pullbackProj {X : Type} (G : SmallGpd) (f : X → G.Obj) :
    GpdHomOver (pullbackGpd G f) G f where
  onHom m := m
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Formal paths in Higgins' universal groupoid `U_f(G) = f_* G` along `f : G.Obj → Y`. -/
inductive HPath {G : SmallGpd} {Y : Type} (f : G.Obj → Y) : Y → Y → Type
  | nil (y : Y) : HPath f y y
  | cons {a b : G.Obj} {z : Y} (m : G.Hom a b) (rest : HPath f (f b) z) : HPath f (f a) z

/-- Generating relation for Higgins' universal groupoid: identity collapse,
    composition collapse, and congruence under `cons`. -/
inductive HRel {G : SmallGpd} {Y : Type} (f : G.Obj → Y) :
    ∀ {x y : Y}, HPath f x y → HPath f x y → Prop
  | id_step {a : G.Obj} {z : Y} (p : HPath f (f a) z) :
      HRel f (HPath.cons (G.id a) p) p
  | comp_step {a b c : G.Obj} {z : Y} (m₂ : G.Hom b c) (m₁ : G.Hom a b)
      (p : HPath f (f c) z) :
      HRel f (HPath.cons (G.comp m₂ m₁) p) (HPath.cons m₁ (HPath.cons m₂ p))
  | cong_cons {a b : G.Obj} {z : Y} (m : G.Hom a b)
      {p q : HPath f (f b) z} :
      HRel f p q → HRel f (HPath.cons m p) (HPath.cons m q)

/-- Concatenation of formal Higgins paths. -/
def HPath.append {G : SmallGpd} {Y : Type} {f : G.Obj → Y} :
    ∀ {x y z : Y}, HPath f x y → HPath f y z → HPath f x z
  | _, _, _, .nil _, q => q
  | _, _, _, .cons m rest, q => .cons m (rest.append q)

/-- Formal inverse of a Higgins path. -/
def HPath.inv {G : SmallGpd} {Y : Type} {f : G.Obj → Y} :
    ∀ {x y : Y}, HPath f x y → HPath f y x
  | _, _, .nil y => .nil y
  | _, _, .cons m rest => rest.inv.append (HPath.cons (G.inv m) (.nil _))

/-- Higgins' universal groupoid `U_f(G) = f_* G` with object type `Y` along `f : G.Obj → Y`. -/
def higginsGpd {Y : Type} (G : SmallGpd) (f : G.Obj → Y) : SmallGpd :=
  have append_assoc : ∀ {w x y z : Y} (p : HPath f w x) (q : HPath f x y) (r : HPath f y z),
      (p.append q).append r = p.append (q.append r) := by
    intro w x y z p
    induction p with
    | nil _ => intro _ _; rfl
    | cons m rest ih => intro q r; exact congrArg (HPath.cons m) (ih q r)
  have append_nil : ∀ {x y : Y} (p : HPath f x y), p.append (.nil y) = p := by
    intro x y p
    induction p with
    | nil _ => rfl
    | cons m rest ih => exact congrArg (HPath.cons m) ih
  have rel_append_left : ∀ {x y z : Y} {p q : HPath f x y},
      HRel f p q → ∀ (r : HPath f y z), HRel f (p.append r) (q.append r) := by
    intro x y z p q h r
    induction h with
    | id_step p => exact HRel.id_step (p.append r)
    | comp_step m₂ m₁ p => exact HRel.comp_step m₂ m₁ (p.append r)
    | cong_cons m _ ih => exact HRel.cong_cons m (ih r)
  have rel_append_right : ∀ {x y z : Y} (p : HPath f x y) {q r : HPath f y z},
      HRel f q r → HRel f (p.append q) (p.append r) := by
    intro x y z p q r h
    induction p with
    | nil _ => exact h
    | cons m rest ih => exact HRel.cong_cons m (ih h)
  let hComp : ∀ {x y z : Y}, Quot (@HRel G Y f y z) → Quot (@HRel G Y f x y) →
      Quot (@HRel G Y f x z) :=
    fun {x y z} q p =>
      Quot.lift
        (fun p' => Quot.lift (fun q' => Quot.mk _ (p'.append q'))
          (fun _ _ h => Quot.sound (rel_append_right p' h)) q)
        (fun _ _ h => by
          induction q using Quot.ind with
          | _ q' => exact Quot.sound (rel_append_left h q'))
        p
  have inv_comp_path : ∀ {x y : Y} (p : HPath f x y),
      Quot.mk (@HRel G Y f x x) (p.append p.inv) = Quot.mk _ (.nil x) := by
    intro x y p
    induction p with
    | nil _ => rfl
    | cons m rest ih =>
        have h3 : Quot.mk (@HRel G Y f _ _) (HPath.cons m (rest.append rest.inv)) =
            Quot.mk _ (HPath.cons m (.nil _)) :=
          congrArg (Quot.lift (fun s => Quot.mk (@HRel G Y f _ _) (HPath.cons m s))
            (fun _ _ hr => Quot.sound (HRel.cong_cons m hr))) ih
        calc Quot.mk _ ((HPath.cons m rest).append (rest.inv.append (HPath.cons (G.inv m) (.nil _))))
            = hComp (Quot.mk _ (HPath.cons (G.inv m) (.nil _)))
                (Quot.mk _ (HPath.cons m (rest.append rest.inv))) := by
                change Quot.mk _ (HPath.cons m (rest.append (rest.inv.append (HPath.cons (G.inv m) (.nil _))))) =
                  Quot.mk _ (HPath.cons m ((rest.append rest.inv).append (HPath.cons (G.inv m) (.nil _))))
                rw [append_assoc]
          _ = hComp (Quot.mk _ (HPath.cons (G.inv m) (.nil _)))
                (Quot.mk _ (HPath.cons m (.nil _))) := by rw [h3]
          _ = Quot.mk _ (HPath.cons m (HPath.cons (G.inv m) (.nil _))) := rfl
          _ = Quot.mk _ (HPath.cons (G.comp (G.inv m) m) (.nil _)) :=
                (Quot.sound (HRel.comp_step (G.inv m) m (.nil _))).symm
          _ = Quot.mk _ (HPath.cons (G.id _) (.nil _)) := by rw [G.inv_comp]
          _ = Quot.mk _ (.nil _) := Quot.sound (HRel.id_step (.nil _))
  have comp_inv_path : ∀ {x y : Y} (p : HPath f x y),
      Quot.mk (@HRel G Y f y y) (p.inv.append p) = Quot.mk _ (.nil y) := by
    intro x y p
    induction p with
    | nil _ => rfl
    | cons m rest ih =>
        calc Quot.mk _ ((rest.inv.append (HPath.cons (G.inv m) (.nil _))).append (HPath.cons m rest))
            = hComp (Quot.mk _ (HPath.cons (G.inv m) (HPath.cons m rest))) (Quot.mk _ rest.inv) := by
                change Quot.mk _ ((rest.inv.append (HPath.cons (G.inv m) (.nil _))).append (HPath.cons m rest)) =
                  Quot.mk _ (rest.inv.append (HPath.cons (G.inv m) (HPath.cons m rest)))
                rw [append_assoc]; rfl
          _ = hComp (Quot.mk _ (HPath.cons (G.comp m (G.inv m)) rest)) (Quot.mk _ rest.inv) := by
                rw [(Quot.sound (HRel.comp_step m (G.inv m) rest)).symm]
          _ = hComp (Quot.mk _ (HPath.cons (G.id _) rest)) (Quot.mk _ rest.inv) := by
                rw [G.comp_inv]
          _ = hComp (Quot.mk _ rest) (Quot.mk _ rest.inv) := by
                rw [Quot.sound (HRel.id_step rest)]
          _ = Quot.mk _ (rest.inv.append rest) := rfl
          _ = Quot.mk _ (.nil _) := ih
  have inv_sound : ∀ {x y : Y} {p q : HPath f x y},
      HRel f p q → Quot.mk (@HRel G Y f y x) p.inv = Quot.mk _ q.inv := by
    intro x y p q h
    have hpq : Quot.mk (@HRel G Y f x y) p = Quot.mk _ q := Quot.sound h
    calc Quot.mk _ p.inv
        = Quot.mk _ (p.inv.append (.nil x)) := by rw [append_nil]
      _ = hComp (Quot.mk _ (.nil x)) (Quot.mk _ p.inv) := rfl
      _ = hComp (Quot.mk _ (q.append q.inv)) (Quot.mk _ p.inv) := by rw [inv_comp_path]
      _ = hComp (Quot.mk _ q.inv) (hComp (Quot.mk _ q) (Quot.mk _ p.inv)) := by
            change Quot.mk _ (p.inv.append (q.append q.inv)) =
              Quot.mk _ ((p.inv.append q).append q.inv)
            rw [append_assoc]
      _ = hComp (Quot.mk _ q.inv) (hComp (Quot.mk _ p) (Quot.mk _ p.inv)) := by rw [hpq]
      _ = hComp (Quot.mk _ q.inv) (Quot.mk _ (.nil y)) := by
            change hComp (Quot.mk _ q.inv) (Quot.mk _ (p.inv.append p)) = _
            rw [comp_inv_path]
      _ = Quot.mk _ q.inv := rfl
  { Obj := Y
    Hom := fun x y => Quot (@HRel G Y f x y)
    id := fun y => Quot.mk _ (.nil y)
    comp := @hComp
    inv := fun {x y} p => Quot.lift (fun p' => Quot.mk _ p'.inv) (fun _ _ h => inv_sound h) p
    id_comp := by
      intro a b p
      induction p using Quot.ind with
      | _ p' => exact congrArg (Quot.mk _) (append_nil p')
    comp_id := by
      intro a b p
      induction p using Quot.ind with
      | _ _ => rfl
    comp_assoc := by
      intro a b c d h g p
      induction p using Quot.ind with | _ p' =>
      induction g using Quot.ind with | _ g' =>
      induction h using Quot.ind with | _ h' =>
      exact congrArg (Quot.mk _) (append_assoc p' g' h').symm
    inv_comp := by
      intro a b p
      induction p using Quot.ind with
      | _ p' => exact inv_comp_path p'
    comp_inv := by
      intro a b p
      induction p using Quot.ind with
      | _ p' => exact comp_inv_path p' }

/-- Canonical coCartesian injection `G → f_* G` over `f`. -/
def higginsInj {Y : Type} (G : SmallGpd) (f : G.Obj → Y) :
    GpdHomOver G (higginsGpd G f) f where
  onHom m := Quot.mk _ (HPath.cons m (.nil _))
  map_id _ := Quot.sound (HRel.id_step (.nil _))
  map_comp g m := Quot.sound (HRel.comp_step g m (.nil _))

/-! ### 5. Concrete Positive and Negative Witnesses -/

/-- The indiscrete interval groupoid `I` on `Bool` (two objects, unique isomorphism). -/
def intervalGpd : SmallGpd where
  Obj := Bool
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  inv _ := PUnit.unit
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  inv_comp _ := rfl
  comp_inv _ := rfl

/-- The canonical loop generator in `higginsGpd intervalGpd (fun _ => PUnit.unit)`
    obtained by identifying the two endpoints of the interval groupoid `I`. -/
def freeLoopGen :
    (higginsGpd intervalGpd (fun _ => PUnit.unit)).Hom PUnit.unit PUnit.unit :=
  (higginsInj intervalGpd (fun _ => PUnit.unit)).onHom (a := false) (b := true) PUnit.unit

/-- Natural-number power of an endomorphism in a groupoid. -/
def gpdPow (G : SmallGpd) {a : G.Obj} (g : G.Hom a a) : Nat → G.Hom a a
  | 0 => G.id a
  | n + 1 => G.comp g (gpdPow G g n)

/-- The skeleton `FinSet` of finite sets and functions (`Obj := Nat`, `Hom m n := Fin m → Fin n`). -/
def finSetCat : SmallCat where
  Obj := Nat
  Hom m n := Fin m → Fin n
  id _ x := x
  comp g f x := g (f x)
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- Monomorphisms (injective functions) in `finSetCat`. -/
def isMonoFin {m n : Nat} (f : Fin m → Fin n) : Prop :=
  ∀ x y : Fin m, f x = f y → x = y

/-! ### 6. Main Theorem (`OMA.S_mo_140747.main`) -/

/--
**Main Theorem (MO 140747 — Bifibration of the Object Functor for Groupoid Objects)**:
1. **OFS / $(\infty,1)$-Topos Fibration**: For any category `C` with an orthogonal
   factorization system `(E, M)` (modeling `(EffEpi, Mono)` under
   `Gpd(C) ≃ EffEpi(C)`), `dom : Arr_E(C) → C` is a Cartesian fibration.
2. **OFS / $(\infty,1)$-Topos Opfibration & Group-Object Reflection**: If `C` also has
   pushouts, `dom : Arr_E(C) → C` is a coCartesian opfibration; and if `C` has a
   terminal object `1`, `Arr_E(C)` admits the reflection onto group objects
   `(1 → Y ⨿_X 1)`.
3. **1-Categorical Groupoid Fibration**: For any small groupoid `G` and `f : X → G.Obj`,
   the pullback groupoid `pullbackGpd G f` is a strict Cartesian lift of `f`, giving
   an exact equivalence `GpdHomOver H (pullbackGpd G f) h ≃ GpdHomOver H G (f ∘ h)`.
4. **1-Categorical Groupoid Opfibration (Higgins' Universal Groupoid)**: For any small
   groupoid `G` and `f : G.Obj → Y`, `higginsGpd G f` is a strict coCartesian lift of
   `f`, giving an exact equivalence
   `GpdHomOver (higginsGpd G f) H h ≃ GpdHomOver G H (h ∘ f)`.
5. **Positive Witness (Free Group `ℤ` from Singleton Identification)**: Identifying the
   two vertices of `intervalGpd` via `Bool → PUnit` produces a 1-object groupoid whose
   canonical generator `freeLoopGen` has infinite order (`∀ n, n ≠ 0 → gen^n ≠ id`).
6. **Negative Witness (Failure for `Mono`)**: On `finSetCat`, `dom : Arr_Mono(Type) → Type`
   is NOT a Cartesian fibration, proving that the left class `E` (`EffEpi`) is essential.
-/
theorem main :
    (∀ (C : SmallCat) (F : OFS C), IsDomFibration C F.isE) ∧
    (∀ (C : SmallCat) (F : OFS C), HasPushouts C →
      IsDomOpfibration C F.isE ∧
      (∀ (T : TerminalObj C), HasGroupObjectReflection C T F.isE)) ∧
    (∀ (G H : SmallGpd) (X : Type) (f : X → G.Obj) (h : H.Obj → X),
      Nonempty (GpdHomOver H (pullbackGpd G f) h ≃ GpdHomOver H G (fun x => f (h x)))) ∧
    (∀ (G H : SmallGpd) (Y : Type) (f : G.Obj → Y) (h : Y → H.Obj),
      Nonempty (GpdHomOver (higginsGpd G f) H h ≃ GpdHomOver G H (fun x => h (f x)))) ∧
    (∀ n : Nat, n ≠ 0 →
      gpdPow (higginsGpd intervalGpd (fun _ => PUnit.unit)) freeLoopGen n ≠
        (higginsGpd intervalGpd (fun _ => PUnit.unit)).id PUnit.unit) ∧
    (¬ IsDomFibration finSetCat (@isMonoFin)) := by
  sorry

end OMA.S_mo_140747
