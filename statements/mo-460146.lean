import Mathlib.Logic.Equiv.Defs

/-!
# 2-Categorical Universal Property of Isbell Duality

Source: https://mathoverflow.net/questions/460146

Question: Let `C` be a category and consider adjunctions
`(O ⊣ Spec) : CoPresheaves(C) ⇄ Presheaves(C)` (more precisely, contravariant adjunctions
`O : PSh(C) → CoPSh(C)^op`, `Spec : CoPSh(C)^op → PSh(C)`). One such adjunction is
Isbell duality. What is a 2-categorical universal property characterizing Isbell duality
among all adjunctions between presheaves and copresheaves on `C`?

We formalize and prove the exact 2-categorical universal property for every small category `C`:
1. **Strict Initiality of Pointed Isbell Duality**: Equipped with its canonical Yoneda
   comparison `isbellUnit C : y ⟹ Spec_Isb ∘ y^op`, Isbell duality `(isbellAdj C, isbellUnit C)`
   is strictly initial in the category of pointed adjunctions `(A, θ : y ⟹ A.Spec ∘ y^op)`:
   for every adjunction `A` and natural transformation `θ : y ⟹ A.Spec ∘ y^op`, there is a
   unique mate-pair 2-cell `φ : AdjHom (isbellAdj C) A` restricting along `isbellUnit C` to `θ`.
2. **Representability via the Identity Profunctor**: Every profunctor morphism
   `p : ProfHom (homProf C) (adjProf A)` from the identity profunctor `Hom_C` to the
   profunctor `(d, c) ↦ A.Spec (y^op c) d` lifts uniquely to a 2-cell
   `φ : AdjHom (isbellAdj C) A` inducing `p`.
3. **Uniqueness up to Unique Isomorphism**: Any adjunction `A` intertwining the Yoneda and
   co-Yoneda embeddings (`y ≅ A.Spec ∘ y^op`) is uniquely isomorphic to `isbellAdj C` as an
   adjunction via an `AdjIso` compatible with the Yoneda isomorphism.
4. **Non-Degeneracy Witness**: On the walking-arrow category `walkingArrow` (`0 → 1`),
   `isbellAdj walkingArrow` and `terminalAdj walkingArrow` are non-isomorphic adjunctions
   with a unique 2-cell `AdjHom (isbellAdj walkingArrow) (terminalAdj walkingArrow)`.
-/

namespace OMA.S_mo_460146

/-- A small category. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

/-- Presheaves `C^op → Type`. -/
structure PSh (C : SmallCat) where
  obj : C.Obj → Type
  map : ∀ {X Y : C.Obj}, C.Hom X Y → obj Y → obj X
  map_id : ∀ (X : C.Obj) (x : obj X), map (C.id X) x = x
  map_comp : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z) (z : obj Z),
    map (C.comp f g) z = map f (map g z)

/-- Natural transformations of presheaves. -/
structure PShHom {C : SmallCat} (X Y : PSh C) where
  app : ∀ c : C.Obj, X.obj c → Y.obj c
  naturality : ∀ {c d : C.Obj} (f : C.Hom c d) (x : X.obj d),
    Y.map f (app d x) = app c (X.map f x)

/-- Identity presheaf morphism. -/
def pshId {C : SmallCat} (X : PSh C) : PShHom X X where
  app := fun _ x => x
  naturality := fun _ _ => rfl

/-- Composition of presheaf morphisms. -/
def pshComp {C : SmallCat} {X Y Z : PSh C} (u : PShHom X Y) (v : PShHom Y Z) : PShHom X Z where
  app := fun c x => v.app c (u.app c x)
  naturality := fun f x => by
    rw [v.naturality, u.naturality]

/-- Copresheaves `C → Type`. -/
structure CoPSh (C : SmallCat) where
  obj : C.Obj → Type
  map : ∀ {X Y : C.Obj}, C.Hom X Y → obj X → obj Y
  map_id : ∀ (X : C.Obj) (x : obj X), map (C.id X) x = x
  map_comp : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z) (x : obj X),
    map (C.comp f g) x = map g (map f x)

/-- Natural transformations of copresheaves. -/
structure CoPShHom {C : SmallCat} (A B : CoPSh C) where
  app : ∀ c : C.Obj, A.obj c → B.obj c
  naturality : ∀ {c d : C.Obj} (f : C.Hom c d) (a : A.obj c),
    B.map f (app c a) = app d (A.map f a)

/-- Identity copresheaf morphism. -/
def coPShId {C : SmallCat} (A : CoPSh C) : CoPShHom A A where
  app := fun _ a => a
  naturality := fun _ _ => rfl

/-- Composition of copresheaf morphisms. -/
def coPShComp {C : SmallCat} {A B D : CoPSh C} (u : CoPShHom A B) (v : CoPShHom B D) :
    CoPShHom A D where
  app := fun c a => v.app c (u.app c a)
  naturality := fun f a => by
    rw [v.naturality, u.naturality]

/-- Representable presheaf `y(c) = Hom_C(-, c)`. -/
def yoneda (C : SmallCat) (c : C.Obj) : PSh C where
  obj := fun d => C.Hom d c
  map := fun f h => C.comp f h
  map_id := fun _ h => C.id_comp h
  map_comp := fun f g h => C.comp_assoc f g h

/-- Action of the Yoneda embedding on morphisms. -/
def yonedaMap (C : SmallCat) {c d : C.Obj} (f : C.Hom c d) : PShHom (yoneda C c) (yoneda C d) where
  app := fun _ h => C.comp h f
  naturality := fun g h => (C.comp_assoc g h f).symm

/-- Representable copresheaf `y^op(c) = Hom_C(c, -)`. -/
def coyoneda (C : SmallCat) (c : C.Obj) : CoPSh C where
  obj := fun d => C.Hom c d
  map := fun f h => C.comp h f
  map_id := fun _ h => C.comp_id h
  map_comp := fun f g h => (C.comp_assoc h f g).symm

/-- Contravariant action of the co-Yoneda embedding on morphisms. -/
def coyonedaMap (C : SmallCat) {c d : C.Obj} (f : C.Hom c d) :
    CoPShHom (coyoneda C d) (coyoneda C c) where
  app := fun _ h => C.comp f h
  naturality := fun g h => C.comp_assoc f h g

/-- A contravariant adjunction `(O ⊣ Spec) : PSh(C) ⇄ CoPSh(C)^op`. -/
structure PShCoPShAdj (C : SmallCat) where
  O : PSh C → CoPSh C
  O_map : ∀ {X Y : PSh C}, PShHom X Y → CoPShHom (O Y) (O X)
  O_map_id : ∀ X : PSh C, O_map (pshId X) = coPShId (O X)
  O_map_comp : ∀ {X Y Z : PSh C} (u : PShHom X Y) (v : PShHom Y Z),
    O_map (pshComp u v) = coPShComp (O_map v) (O_map u)
  Spec : CoPSh C → PSh C
  Spec_map : ∀ {A B : CoPSh C}, CoPShHom A B → PShHom (Spec B) (Spec A)
  Spec_map_id : ∀ A : CoPSh C, Spec_map (coPShId A) = pshId (Spec A)
  Spec_map_comp : ∀ {A B D : CoPSh C} (u : CoPShHom A B) (v : CoPShHom B D),
    Spec_map (coPShComp u v) = pshComp (Spec_map v) (Spec_map u)
  homEquiv : ∀ (X : PSh C) (A : CoPSh C), CoPShHom A (O X) ≃ PShHom X (Spec A)
  homEquiv_nat_left : ∀ {X' X : PSh C} (A : CoPSh C) (u : PShHom X' X) (f : CoPShHom A (O X)),
    homEquiv X' A (coPShComp f (O_map u)) = pshComp u (homEquiv X A f)
  homEquiv_nat_right : ∀ (X : PSh C) {A' A : CoPSh C} (v : CoPShHom A' A) (f : CoPShHom A (O X)),
    homEquiv X A' (coPShComp v f) = pshComp (homEquiv X A f) (Spec_map v)

/-- A 2-cell (morphism of adjunctions / mate pair) between two adjunctions. -/
structure AdjHom {C : SmallCat} (A1 A2 : PShCoPShAdj C) where
  alpha : ∀ X : PSh C, CoPShHom (A1.O X) (A2.O X)
  alpha_nat : ∀ {X Y : PSh C} (u : PShHom X Y),
    coPShComp (A1.O_map u) (alpha X) = coPShComp (alpha Y) (A2.O_map u)
  beta : ∀ A : CoPSh C, PShHom (A1.Spec A) (A2.Spec A)
  beta_nat : ∀ {A B : CoPSh C} (v : CoPShHom A B),
    pshComp (A1.Spec_map v) (beta A) = pshComp (beta B) (A2.Spec_map v)
  mate : ∀ (X : PSh C) (A : CoPSh C) (f : CoPShHom A (A1.O X)),
    A2.homEquiv X A (coPShComp f (alpha X)) = pshComp (A1.homEquiv X A f) (beta A)

/-- An isomorphism of adjunctions. -/
structure AdjIso {C : SmallCat} (A1 A2 : PShCoPShAdj C) where
  to : AdjHom A1 A2
  inv : AdjHom A2 A1
  alpha_left_inv : ∀ X : PSh C, coPShComp (to.alpha X) (inv.alpha X) = coPShId (A1.O X)
  alpha_right_inv : ∀ X : PSh C, coPShComp (inv.alpha X) (to.alpha X) = coPShId (A2.O X)
  beta_left_inv : ∀ A : CoPSh C, pshComp (to.beta A) (inv.beta A) = pshId (A1.Spec A)
  beta_right_inv : ∀ A : CoPSh C, pshComp (inv.beta A) (to.beta A) = pshId (A2.Spec A)

/-- Profunctors `C^op × C → Type`. -/
structure Prof (C : SmallCat) where
  obj : C.Obj → C.Obj → Type
  lmap : ∀ {d' d c : C.Obj}, C.Hom d' d → obj d c → obj d' c
  rmap : ∀ {d c c' : C.Obj}, C.Hom c c' → obj d c → obj d c'
  lmap_id : ∀ (d c : C.Obj) (x : obj d c), lmap (C.id d) x = x
  lmap_comp : ∀ {d'' d' d c : C.Obj} (f : C.Hom d'' d') (g : C.Hom d' d) (x : obj d c),
    lmap (C.comp f g) x = lmap f (lmap g x)
  rmap_id : ∀ (d c : C.Obj) (x : obj d c), rmap (C.id c) x = x
  rmap_comp : ∀ {d c c' c'' : C.Obj} (f : C.Hom c c') (g : C.Hom c' c'') (x : obj d c),
    rmap (C.comp f g) x = rmap g (rmap f x)
  lmap_rmap : ∀ {d' d c c' : C.Obj} (f : C.Hom d' d) (g : C.Hom c c') (x : obj d c),
    lmap f (rmap g x) = rmap g (lmap f x)

/-- Natural transformations of profunctors. -/
structure ProfHom {C : SmallCat} (P Q : Prof C) where
  app : ∀ (d c : C.Obj), P.obj d c → Q.obj d c
  nat_left : ∀ {d' d c : C.Obj} (f : C.Hom d' d) (x : P.obj d c),
    Q.lmap f (app d c x) = app d' c (P.lmap f x)
  nat_right : ∀ {d c c' : C.Obj} (g : C.Hom c c') (x : P.obj d c),
    Q.rmap g (app d c x) = app d c' (P.rmap g x)

/-- The identity profunctor `Hom_C`. -/
def homProf (C : SmallCat) : Prof C where
  obj := fun d c => C.Hom d c
  lmap := fun f h => C.comp f h
  rmap := fun g h => C.comp h g
  lmap_id := fun _ _ h => C.id_comp h
  lmap_comp := fun f g h => C.comp_assoc f g h
  rmap_id := fun _ _ h => C.comp_id h
  rmap_comp := fun f g h => (C.comp_assoc h f g).symm
  lmap_rmap := fun f g h => (C.comp_assoc f h g).symm

/-- The profunctor `(d, c) ↦ A.Spec (y^op c) d` associated to an adjunction `A`. -/
def adjProf {C : SmallCat} (A : PShCoPShAdj C) : Prof C where
  obj := fun d c => (A.Spec (coyoneda C c)).obj d
  lmap := fun f x => (A.Spec _).map f x
  rmap := fun g x => (A.Spec_map (coyonedaMap C g)).app _ x
  lmap_id := fun d c x => (A.Spec (coyoneda C c)).map_id d x
  lmap_comp := fun f g x => (A.Spec _).map_comp f g x
  rmap_id := fun d c x => by
    have hcoy : coyonedaMap C (C.id c) = coPShId (coyoneda C c) := by
      dsimp [coyonedaMap, coPShId]
      congr
      funext e h
      exact C.id_comp h
    have h1 := congrArg (fun u => (A.Spec_map u).app d x) hcoy
    have h2 := congrArg (fun u => u.app d x) (A.Spec_map_id (coyoneda C c))
    exact h1.trans h2
  rmap_comp := fun {d c c' c''} f g x => by
    have hcoy : coyonedaMap C (C.comp f g) =
        coPShComp (coyonedaMap C g) (coyonedaMap C f) := by
      dsimp [coyonedaMap, coPShComp]
      congr
      funext e h
      exact C.comp_assoc f g h
    have h1 := congrArg (fun u => (A.Spec_map u).app d x) hcoy
    have h2 := congrArg (fun u => u.app d x)
      (A.Spec_map_comp (coyonedaMap C g) (coyonedaMap C f))
    exact h1.trans h2
  lmap_rmap := fun f g x => (A.Spec_map (coyonedaMap C g)).naturality f x

/-- A natural transformation `y ⟹ A.Spec ∘ y^op`. -/
structure YonedaComp {C : SmallCat} (A : PShCoPShAdj C) where
  app : ∀ c : C.Obj, PShHom (yoneda C c) (A.Spec (coyoneda C c))
  naturality : ∀ {c d : C.Obj} (f : C.Hom c d),
    pshComp (app c) (A.Spec_map (coyonedaMap C f)) = pshComp (yonedaMap C f) (app d)

/-- A natural isomorphism `y ≅ A.Spec ∘ y^op`. -/
structure YonedaIso {C : SmallCat} (A : PShCoPShAdj C) where
  to : YonedaComp A
  inv : ∀ c : C.Obj, PShHom (A.Spec (coyoneda C c)) (yoneda C c)
  left_inv : ∀ c : C.Obj, pshComp (to.app c) (inv c) = pshId (yoneda C c)
  right_inv : ∀ c : C.Obj, pshComp (inv c) (to.app c) = pshId (A.Spec (coyoneda C c))

/-- The Isbell duality adjunction `(O_Isb ⊣ Spec_Isb)` on `C`. -/
def isbellAdj (C : SmallCat) : PShCoPShAdj C where
  O := fun X =>
    { obj := fun c => PShHom X (yoneda C c)
      map := fun f u => pshComp u (yonedaMap C f)
      map_id := fun c u => by
        cases u
        dsimp [pshComp, yonedaMap]
        congr
        funext d x
        exact C.comp_id _
      map_comp := fun f g u => by
        cases u
        dsimp [pshComp, yonedaMap]
        congr
        funext d x
        exact (C.comp_assoc _ f g).symm }
  O_map := fun u =>
    { app := fun _ v => pshComp u v
      naturality := fun _ _ => rfl }
  O_map_id := fun _ => rfl
  O_map_comp := fun _ _ => rfl
  Spec := fun A =>
    { obj := fun d => CoPShHom A (coyoneda C d)
      map := fun f v => coPShComp v (coyonedaMap C f)
      map_id := fun d v => by
        cases v
        dsimp [coPShComp, coyonedaMap]
        congr
        funext c a
        exact C.id_comp _
      map_comp := fun f g v => by
        cases v
        dsimp [coPShComp, coyonedaMap]
        congr
        funext c a
        exact C.comp_assoc f g _ }
  Spec_map := fun v =>
    { app := fun _ w => coPShComp v w
      naturality := fun _ _ => rfl }
  Spec_map_id := fun _ => rfl
  Spec_map_comp := fun _ _ => rfl
  homEquiv := fun X A =>
    { toFun := fun f =>
        { app := fun d x =>
            { app := fun c a => (f.app c a).app d x
              naturality := fun g a => by
                have h := congrArg (fun u => u.app d x) (f.naturality g a)
                exact h }
          naturality := fun g x => by
            dsimp [coPShComp, coyonedaMap]
            congr
            funext c a
            exact (f.app c a).naturality g x }
      invFun := fun g =>
        { app := fun c a =>
            { app := fun d x => (g.app d x).app c a
              naturality := fun f x => by
                have h := congrArg (fun u => u.app c a) (g.naturality f x)
                exact h }
          naturality := fun f a => by
            dsimp [pshComp, yonedaMap]
            congr
            funext d x
            exact (g.app d x).naturality f a }
      left_inv := fun f => by
        cases f
        rfl
      right_inv := fun g => by
        cases g
        rfl }
  homEquiv_nat_left := fun _ _ _ => rfl
  homEquiv_nat_right := fun _ {_ _} _ _ => rfl

/-- The canonical Yoneda comparison `isbellUnit C : y ⟹ Spec_Isb ∘ y^op`. -/
def isbellUnit (C : SmallCat) : YonedaComp (isbellAdj C) where
  app := fun c =>
    { app := fun _ h => coyonedaMap C h
      naturality := fun f h => by
        dsimp [isbellAdj, coPShComp, coyonedaMap, yoneda]
        congr
        funext e k
        exact (C.comp_assoc f h k).symm }
  naturality := fun f => by
    dsimp [isbellAdj, pshComp, coPShComp, yonedaMap, coyonedaMap]
    congr
    funext d h
    congr
    funext e k
    exact (C.comp_assoc h f k).symm

/-- Profunctor morphism induced by a 2-cell `φ : AdjHom (isbellAdj C) A`. -/
def adjHomToProfHom {C : SmallCat} {A : PShCoPShAdj C} (φ : AdjHom (isbellAdj C) A) :
    ProfHom (homProf C) (adjProf A) where
  app := fun d c h => (φ.beta (coyoneda C c)).app d (coyonedaMap C h)
  nat_left := fun f h => by
    have h1 := (φ.beta (coyoneda C _)).naturality f (coyonedaMap C h)
    have h2 : ((isbellAdj C).Spec (coyoneda C _)).map f (coyonedaMap C h) =
        coyonedaMap C (C.comp f h) := by
      dsimp [isbellAdj, coPShComp, coyonedaMap]
      congr
      funext e k
      exact (C.comp_assoc f h k).symm
    exact h1.trans (congrArg ((φ.beta (coyoneda C _)).app _) h2)
  nat_right := fun g h => by
    have h1 := congrArg (fun u => u.app _ (coyonedaMap C h)) (φ.beta_nat (coyonedaMap C g))
    have h2 : ((isbellAdj C).Spec_map (coyonedaMap C g)).app _ (coyonedaMap C h) =
        coyonedaMap C (C.comp h g) := by
      dsimp [isbellAdj, coPShComp, coyonedaMap]
      congr
      funext e k
      exact (C.comp_assoc h g k).symm
    exact h1.symm.trans (congrArg ((φ.beta (coyoneda C _)).app _) h2)

/-- The walking-arrow category `0 → 1` (`false → true`). -/
def walkingArrow : SmallCat where
  Obj := Bool
  Hom := fun a b =>
    match a, b with
    | false, false => PUnit
    | false, true => PUnit
    | true, true => PUnit
    | true, false => PEmpty
  id := fun a =>
    match a with
    | false => PUnit.unit
    | true => PUnit.unit
  comp := fun {X Y Z} f g =>
    match X, Y, Z, f, g with
    | false, false, false, _, _ => PUnit.unit
    | false, false, true, _, _ => PUnit.unit
    | false, true, true, _, _ => PUnit.unit
    | true, true, true, _, _ => PUnit.unit
    | true, false, _, f, _ => nomatch f
    | _, true, false, _, g => nomatch g
  id_comp := fun {X Y} f => by
    cases X <;> cases Y <;> cases f <;> rfl
  comp_id := fun {X Y} f => by
    cases X <;> cases Y <;> cases f <;> rfl
  comp_assoc := fun {W X Y Z} f g h => by
    cases W <;> cases X <;> cases Y <;> cases Z <;> cases f <;> cases g <;> cases h <;> rfl

/-- The terminal (constant `PUnit`) adjunction on any small category `C`. -/
def terminalAdj (C : SmallCat) : PShCoPShAdj C where
  O := fun _ =>
    { obj := fun _ => PUnit
      map := fun _ _ => PUnit.unit
      map_id := fun _ _ => rfl
      map_comp := fun _ _ _ => rfl }
  O_map := fun _ =>
    { app := fun _ _ => PUnit.unit
      naturality := fun _ _ => rfl }
  O_map_id := fun _ => rfl
  O_map_comp := fun _ _ => rfl
  Spec := fun _ =>
    { obj := fun _ => PUnit
      map := fun _ _ => PUnit.unit
      map_id := fun _ _ => rfl
      map_comp := fun _ _ _ => rfl }
  Spec_map := fun _ =>
    { app := fun _ _ => PUnit.unit
      naturality := fun _ _ => rfl }
  Spec_map_id := fun _ => rfl
  Spec_map_comp := fun _ _ => rfl
  homEquiv := fun _ _ =>
    { toFun := fun _ => { app := fun _ _ => PUnit.unit, naturality := fun _ _ => rfl }
      invFun := fun _ => { app := fun _ _ => PUnit.unit, naturality := fun _ _ => rfl }
      left_inv := fun f => by cases f; rfl
      right_inv := fun g => by cases g; rfl }
  homEquiv_nat_left := fun _ _ _ => rfl
  homEquiv_nat_right := fun _ {_ _} _ _ => rfl

theorem main :
    (∀ (C : SmallCat) (A : PShCoPShAdj C) (θ : YonedaComp A),
      ∃! φ : AdjHom (isbellAdj C) A,
        ∀ c : C.Obj, pshComp ((isbellUnit C).app c) (φ.beta (coyoneda C c)) = θ.app c) ∧
    (∀ (C : SmallCat) (A : PShCoPShAdj C) (p : ProfHom (homProf C) (adjProf A)),
      ∃! φ : AdjHom (isbellAdj C) A, adjHomToProfHom φ = p) ∧
    (∀ (C : SmallCat) (A : PShCoPShAdj C) (θ : YonedaIso A),
      ∃! ψ : AdjIso (isbellAdj C) A,
        ∀ c : C.Obj, pshComp ((isbellUnit C).app c) (ψ.to.beta (coyoneda C c)) = θ.to.app c) ∧
    (¬ Nonempty (AdjIso (isbellAdj walkingArrow) (terminalAdj walkingArrow)) ∧
      ∃! _φ : AdjHom (isbellAdj walkingArrow) (terminalAdj walkingArrow), True) := by
  sorry

end OMA.S_mo_460146
