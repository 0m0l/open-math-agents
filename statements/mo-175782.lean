import Mathlib.Logic.Basic

/-!
# Naive vs. Derived Simplicial Mapping Spaces from Presheaves to Simplicial Presheaves (MO 175782)

Given a small category `C`, a presheaf of sets `Y : C^op → Type`, and a simplicial
presheaf `X : C^op → sSet`, the naive simplicial mapping space `NaiveMapSpace Y X`
has `n`-simplices `PShHom Y (X.level n)`. This file formalizes from first principles:

1. **Representables and Coproducts of Representables**: For any representable `y(c)` or
   coproduct of representables `Y = ∐_i y(c_i)`, `NaiveMapSpace Y X` is isomorphic as a
   simplicial set to `X(c)` (resp. `∏_i X(c_i)`), is a Kan complex whenever `X` is
   objectwise Kan, and agrees on `π₀` with the homotopy-coherent cone space `HoConePi0 Y X`.
2. **Right Kan Extension Identification (`Y = k* y(d)`)**: For any functor `k : C → D` and
   `d : D.Obj`, `NaiveMapSpace (restrictPSh k (yoneda D d)) X` is isomorphic as a
   simplicial set to the strict right Kan extension `(rightKanSSet k X).obj d`.
3. **Essential Image of a Fully Faithful Functor**: When `k : C ↪ D` is fully faithful
   and `d = k(c₀)`, `NaiveMapSpace (restrictPSh k (yoneda D (k.obj c₀))) X` is isomorphic
   to `X(c₀)` and agrees on `π₀` with `HoConePi0` without any fibrancy beyond objectwise Kan.
4. **Checkable Fibrancy Criterion for Pushouts of Representables**: For a pushout
   `Y = y(a) ⨿_{y(c)} y(b)` along `u : c → a`, `v : c → b`, `NaiveMapSpace Y X` is
   isomorphic to the strict pullback `PullbackSSet (X.res u) (X.res v)`; if `X` is
   objectwise Kan and `X.res v : X(b) → X(c)` is a Kan fibration, then `NaiveMapSpace Y X`
   is a Kan complex and the canonical map to `HoPullbackPi0 (X.res u) (X.res v)` is a bijection.
5. **Sharp Negative Counterexample**: There exists a fully faithful inclusion
   `cospanToCone : CospanCat ↪ ConeCat` and an objectwise Kan (projectively fibrant)
   simplicial presheaf `CounterX` on `CospanCat` such that
   `NaiveMapSpace (restrictPSh cospanToCone (yoneda ConeCat ConeObj.d)) CounterX` is empty
   in every simplicial degree, while `HoPullbackPi0 (CounterX.res cospanU) (CounterX.res cospanV)`
   is non-empty (in fact contractible on `π₀`).
-/

namespace OMA.S_mo_175782

/-- A small category. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ a : Obj, Hom a a
  comp : ∀ {a b c : Obj}, Hom a b → Hom b c → Hom a c
  id_comp : ∀ {a b : Obj} (f : Hom a b), comp (id a) f = f
  comp_id : ∀ {a b : Obj} (f : Hom a b), comp f (id b) = f
  comp_assoc : ∀ {a b c d : Obj} (f : Hom a b) (g : Hom b c) (h : Hom c d),
    comp (comp f g) h = comp f (comp g h)

/-- A functor between small categories. -/
structure Functor (C D : SmallCat) where
  obj : C.Obj → D.Obj
  map : ∀ {a b : C.Obj}, C.Hom a b → D.Hom (obj a) (obj b)
  map_id : ∀ a : C.Obj, map (C.id a) = D.id (obj a)
  map_comp : ∀ {a b c : C.Obj} (f : C.Hom a b) (g : C.Hom b c),
    map (C.comp f g) = D.comp (map f) (map g)

/-- A functor is fully faithful if its action on each hom-set is bijective. -/
def IsFullyFaithful {C D : SmallCat} (k : Functor C D) : Prop :=
  ∀ (a b : C.Obj),
    (∀ f g : C.Hom a b, k.map f = k.map g → f = g) ∧
    (∀ h : D.Hom (k.obj a) (k.obj b), ∃ f : C.Hom a b, k.map f = h)

/-- A presheaf of sets on a small category `C`. -/
structure Presheaf (C : SmallCat) where
  obj : C.Obj → Type
  map : ∀ {a b : C.Obj}, C.Hom a b → obj b → obj a
  map_id : ∀ (a : C.Obj) (x : obj a), map (C.id a) x = x
  map_comp : ∀ {a b c : C.Obj} (f : C.Hom a b) (g : C.Hom b c) (x : obj c),
    map (C.comp f g) x = map f (map g x)

/-- A natural transformation between presheaves on `C`. -/
structure PShHom {C : SmallCat} (Y Z : Presheaf C) where
  app : ∀ c : C.Obj, Y.obj c → Z.obj c
  naturality : ∀ {a b : C.Obj} (f : C.Hom a b) (y : Y.obj b),
    Z.map f (app b y) = app a (Y.map f y)

/-- The representable presheaf `y(c) = Hom_C(-, c)`. -/
def yoneda (C : SmallCat) (c : C.Obj) : Presheaf C where
  obj a := C.Hom a c
  map f g := C.comp f g
  map_id _ g := C.id_comp g
  map_comp f g h := C.comp_assoc f g h

/-- The coproduct of an `I`-indexed family of representable presheaves `∐_i y(c_i)`. -/
def coprodRep (C : SmallCat) (I : Type) (ci : I → C.Obj) : Presheaf C where
  obj a := Sigma (fun i : I => C.Hom a (ci i))
  map f p := ⟨p.1, C.comp f p.2⟩
  map_id _ p := Sigma.ext rfl (heq_of_eq (C.id_comp p.2))
  map_comp f g p := Sigma.ext rfl (heq_of_eq (C.comp_assoc f g p.2))

/-- Restriction of a presheaf along a functor `k : C → D`, i.e., `k* Y`. -/
def restrictPSh {C D : SmallCat} (k : Functor C D) (Y : Presheaf D) : Presheaf C where
  obj c := Y.obj (k.obj c)
  map f y := Y.map (k.map f) y
  map_id c y := by rw [k.map_id, Y.map_id]
  map_comp f g y := by rw [k.map_comp, Y.map_comp]

/-- Generating relation for the pushout presheaf `y(a) ⨿_{y(c)} y(b)` at object `x`. -/
inductive PushoutRel {C : SmallCat} {c a b : C.Obj}
    (u : C.Hom c a) (v : C.Hom c b) (x : C.Obj) :
    Sum (C.Hom x a) (C.Hom x b) → Sum (C.Hom x a) (C.Hom x b) → Prop where
  | glue (w : C.Hom x c) :
      PushoutRel u v x (Sum.inl (C.comp w u)) (Sum.inr (C.comp w v))

/-- The pushout presheaf `y(a) ⨿_{y(c)} y(b)` along `u : c → a` and `v : c → b`. -/
def PushoutRep (C : SmallCat) {c a b : C.Obj}
    (u : C.Hom c a) (v : C.Hom c b) : Presheaf C where
  obj x := Quot (PushoutRel u v x)
  map {x y} f := Quot.lift
    (fun s => match s with
      | Sum.inl g => Quot.mk (PushoutRel u v x) (Sum.inl (C.comp f g))
      | Sum.inr g => Quot.mk (PushoutRel u v x) (Sum.inr (C.comp f g)))
    (fun _ _ h => by
      cases h with
      | glue w =>
        dsimp only
        rw [← C.comp_assoc, ← C.comp_assoc]
        exact Quot.sound (PushoutRel.glue (C.comp f w)))
  map_id x := Quot.ind (fun s => by
    cases s with
    | inl g => exact congrArg (Quot.mk (PushoutRel u v x)) (congrArg Sum.inl (C.id_comp g))
    | inr g => exact congrArg (Quot.mk (PushoutRel u v x)) (congrArg Sum.inr (C.id_comp g)))
  map_comp f g := Quot.ind (fun s => by
    cases s with
    | inl h => exact congrArg (Quot.mk _) (congrArg Sum.inl (C.comp_assoc f g h))
    | inr h => exact congrArg (Quot.mk _) (congrArg Sum.inr (C.comp_assoc f g h)))

/-- A simplicial set presented by its `n`-simplices, face maps, and degeneracy maps. -/
structure SimplicialSet where
  obj : Nat → Type
  face : ∀ {n : Nat}, Fin (n + 2) → obj (n + 1) → obj n
  degen : ∀ {n : Nat}, Fin (n + 1) → obj n → obj (n + 1)
  face_face : ∀ {n : Nat} (i j : Fin (n + 2)), i.val ≤ j.val →
    ∀ x : obj (n + 2), face i (face j.succ x) = face j (face i.castSucc x)
  face_degen_lt : ∀ {n : Nat} (i : Fin (n + 2)) (j : Fin (n + 1)), i.val ≤ j.val →
    ∀ x : obj (n + 1),
      face i.castSucc (degen j.succ x) = degen j (face i x)
  face_degen_eq_left : ∀ {n : Nat} (i : Fin (n + 1)) (x : obj n),
    face i.castSucc (degen i x) = x
  face_degen_eq_right : ∀ {n : Nat} (i : Fin (n + 1)) (x : obj n),
    face i.succ (degen i x) = x
  face_degen_gt : ∀ {n : Nat} (i : Fin (n + 2)) (j : Fin (n + 1)), j.val < i.val →
    ∀ x : obj (n + 1),
      face i.succ (degen j.castSucc x) = degen j (face i x)

/-- A morphism of simplicial sets. -/
structure SimplicialMap (X Y : SimplicialSet) where
  map : ∀ n : Nat, X.obj n → Y.obj n
  map_face : ∀ {n : Nat} (i : Fin (n + 2)) (x : X.obj (n + 1)),
    map n (X.face i x) = Y.face i (map (n + 1) x)
  map_degen : ∀ {n : Nat} (i : Fin (n + 1)) (x : X.obj n),
    map (n + 1) (X.degen i x) = Y.degen i (map n x)

/-- Two simplicial sets are isomorphic if there exist mutually inverse simplicial maps. -/
def IsSimplicialIso (X Y : SimplicialSet) : Prop :=
  ∃ (f : SimplicialMap X Y) (g : SimplicialMap Y X),
    (∀ n x, g.map n (f.map n x) = x) ∧
    (∀ n y, f.map n (g.map n y) = y)

/-- Compatibility of a `Λ^{n+1}_k`-horn in a simplicial set `X`. -/
def HornCompat (X : SimplicialSet) {n : Nat} (k : Fin (n + 2))
    (fs : ∀ i : Fin (n + 2), i ≠ k → X.obj n) : Prop :=
  match n with
  | 0 => True
  | m + 1 =>
    ∀ (i j : Fin (m + 2)), i.val ≤ j.val →
      ∀ (hi : i.castSucc ≠ k) (hj : j.succ ≠ k),
        X.face i (fs j.succ hj) = X.face j (fs i.castSucc hi)

/-- Right lifting property of `p : X → T` against the horn inclusion `Λ^{n+1}_k ↪ Δ^{n+1}`. -/
def HasHornLift {X T : SimplicialSet} (p : SimplicialMap X T)
    (n : Nat) (k : Fin (n + 2)) : Prop :=
  ∀ (t : T.obj (n + 1)) (fs : ∀ i : Fin (n + 2), i ≠ k → X.obj n),
    HornCompat X k fs →
    (∀ (i : Fin (n + 2)) (hi : i ≠ k), p.map n (fs i hi) = T.face i t) →
    ∃ x : X.obj (n + 1), p.map (n + 1) x = t ∧
      ∀ (i : Fin (n + 2)) (hi : i ≠ k), X.face i x = fs i hi

/-- A Kan fibration has the right lifting property against all horns. -/
def IsKanFibration {X T : SimplicialSet} (p : SimplicialMap X T) : Prop :=
  ∀ (n : Nat) (k : Fin (n + 2)), HasHornLift p n k

/-- A Kan complex fills all horns `Λ^{n+1}_k`. -/
def IsKanComplex (X : SimplicialSet) : Prop :=
  ∀ (n : Nat) (k : Fin (n + 2)) (fs : ∀ i : Fin (n + 2), i ≠ k → X.obj n),
    HornCompat X k fs →
    ∃ x : X.obj (n + 1), ∀ (i : Fin (n + 2)) (hi : i ≠ k), X.face i x = fs i hi

/-- Elementary 1-simplex adjacency on 0-simplices of `X`. -/
def EdgeRel (X : SimplicialSet) (x y : X.obj 0) : Prop :=
  ∃ e : X.obj 1,
    X.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ e = x ∧
    X.face ⟨0, Nat.zero_lt_succ 1⟩ e = y

/-- Set of connected components `π₀(X)`. -/
def Pi0 (X : SimplicialSet) : Type := Quot (EdgeRel X)

/-- Indexed product of a family of simplicial sets. -/
def ProdSSet (I : Type) (F : I → SimplicialSet) : SimplicialSet where
  obj n := ∀ i : I, (F i).obj n
  face j x i := (F i).face j (x i)
  degen j x i := (F i).degen j (x i)
  face_face j1 j2 h x := funext fun i => (F i).face_face j1 j2 h (x i)
  face_degen_lt j1 j2 h x := funext fun i => (F i).face_degen_lt j1 j2 h (x i)
  face_degen_eq_left j x := funext fun i => (F i).face_degen_eq_left j (x i)
  face_degen_eq_right j x := funext fun i => (F i).face_degen_eq_right j (x i)
  face_degen_gt j1 j2 h x := funext fun i => (F i).face_degen_gt j1 j2 h (x i)

/-- Strict pullback of simplicial sets `S ×_T X`. -/
def PullbackSSet {S X T : SimplicialSet}
    (f : SimplicialMap S T) (p : SimplicialMap X T) : SimplicialSet where
  obj n := { pair : S.obj n × X.obj n // f.map n pair.1 = p.map n pair.2 }
  face i w := ⟨(S.face i w.val.1, X.face i w.val.2),
    (f.map_face i w.val.1).trans ((congrArg (T.face i) w.property).trans (p.map_face i w.val.2).symm)⟩
  degen i w := ⟨(S.degen i w.val.1, X.degen i w.val.2),
    (f.map_degen i w.val.1).trans ((congrArg (T.degen i) w.property).trans (p.map_degen i w.val.2).symm)⟩
  face_face i j hij w := Subtype.ext (Prod.ext (S.face_face i j hij w.val.1) (X.face_face i j hij w.val.2))
  face_degen_lt i j hij w := Subtype.ext (Prod.ext (S.face_degen_lt i j hij w.val.1) (X.face_degen_lt i j hij w.val.2))
  face_degen_eq_left i w := Subtype.ext (Prod.ext (S.face_degen_eq_left i w.val.1) (X.face_degen_eq_left i w.val.2))
  face_degen_eq_right i w := Subtype.ext (Prod.ext (S.face_degen_eq_right i w.val.1) (X.face_degen_eq_right i w.val.2))
  face_degen_gt i j hij w := Subtype.ext (Prod.ext (S.face_degen_gt i j hij w.val.1) (X.face_degen_gt i j hij w.val.2))

/-- A simplicial presheaf on a small category `C`: contravariant functor `C^op → sSet`. -/
structure SimplicialPresheaf (C : SmallCat) where
  obj : C.Obj → SimplicialSet
  res : ∀ {a b : C.Obj}, C.Hom a b → SimplicialMap (obj b) (obj a)
  res_id : ∀ (a : C.Obj) (n : Nat) (x : (obj a).obj n), (res (C.id a)).map n x = x
  res_comp : ∀ {a b c : C.Obj} (f : C.Hom a b) (g : C.Hom b c) (n : Nat) (x : (obj c).obj n),
    (res (C.comp f g)).map n x = (res f).map n ((res g).map n x)

/-- Projective fibrancy: `X` is objectwise a Kan complex. -/
def IsObjectwiseKan {C : SmallCat} (X : SimplicialPresheaf C) : Prop :=
  ∀ c : C.Obj, IsKanComplex (X.obj c)

/-- The `n`-th level presheaf `X_n : C^op → Type` of a simplicial presheaf `X`. -/
def levelPresheaf {C : SmallCat} (X : SimplicialPresheaf C) (n : Nat) : Presheaf C where
  obj c := (X.obj c).obj n
  map f x := (X.res f).map n x
  map_id a x := X.res_id a n x
  map_comp f g x := X.res_comp f g n x

/-- The naive simplicial mapping space `Map^{naive}(Y, X)` with `n`-simplices `Hom(Y, X_n)`. -/
def NaiveMapSpace {C : SmallCat} (Y : Presheaf C) (X : SimplicialPresheaf C) : SimplicialSet where
  obj n := PShHom Y (levelPresheaf X n)
  face i η :=
    { app := fun c y => (X.obj c).face i (η.app c y)
      naturality := fun f y =>
        ((X.res f).map_face i (η.app _ y)).trans (congrArg ((X.obj _).face i) (η.naturality f y)) }
  degen i η :=
    { app := fun c y => (X.obj c).degen i (η.app c y)
      naturality := fun f y =>
        ((X.res f).map_degen i (η.app _ y)).trans (congrArg ((X.obj _).degen i) (η.naturality f y)) }
  face_face i j hij η := by
    cases η
    congr 1
    funext c y
    exact (X.obj c).face_face i j hij _
  face_degen_lt i j hij η := by
    cases η
    congr 1
    funext c y
    exact (X.obj c).face_degen_lt i j hij _
  face_degen_eq_left i η := by
    cases η
    congr 1
    funext c y
    exact (X.obj c).face_degen_eq_left i _
  face_degen_eq_right i η := by
    cases η
    congr 1
    funext c y
    exact (X.obj c).face_degen_eq_right i _
  face_degen_gt i j hij η := by
    cases η
    congr 1
    funext c y
    exact (X.obj c).face_degen_gt i j hij _

/-- Point-set right Kan extension `k_* X` of a simplicial presheaf `X` along `k : C → D`,
    defined via its universal property `(k_* X)(d)_n = Hom_{PSh(C)}(k* y(d), X_n)`. -/
def rightKanSSet {C D : SmallCat} (k : Functor C D) (X : SimplicialPresheaf C) :
    SimplicialPresheaf D where
  obj d := NaiveMapSpace (restrictPSh k (yoneda D d)) X
  res {d1 d2} g :=
    { map := fun n η =>
        { app := fun c h => η.app c (D.comp h g)
          naturality := fun f h =>
            (η.naturality f (D.comp h g)).trans
              (congrArg (η.app _) (D.comp_assoc (k.map f) h g).symm) }
      map_face := fun _ _ => rfl
      map_degen := fun _ _ => rfl }
  res_id d n η := by
    cases η with
    | mk app _ =>
      have hext : ∀ {a1 a2} {n1 n2}, a1 = a2 →
          (PShHom.mk a1 n1 : PShHom (restrictPSh k (yoneda D d)) (levelPresheaf X n)) =
            PShHom.mk a2 n2 := fun h => by subst h; rfl
      exact hext (funext fun c => funext fun h => congrArg (app c) (D.comp_id h))
  res_comp {a _ _} f g n η := by
    cases η with
    | mk app _ =>
      have hext : ∀ {a1 a2} {n1 n2}, a1 = a2 →
          (PShHom.mk a1 n1 : PShHom (restrictPSh k (yoneda D a)) (levelPresheaf X n)) =
            PShHom.mk a2 n2 := fun h => by subst h; rfl
      exact hext (funext fun c => funext fun h => congrArg (app c) (D.comp_assoc h f g).symm)

/-- A homotopy-coherent 2-cone in `X` over the category of elements `el(Y)^op`
    (the 2-skeleton of a 0-simplex in the Bousfield-Kan homotopy limit `holim_{el(Y)^op} X`). -/
structure HoCone {C : SmallCat} (Y : Presheaf C) (X : SimplicialPresheaf C) where
  pt : ∀ c : C.Obj, Y.obj c → (X.obj c).obj 0
  coh : ∀ {c' c : C.Obj} (_ : C.Hom c' c) (_ : Y.obj c), (X.obj c').obj 1
  coh_src : ∀ {c' c : C.Obj} (u : C.Hom c' c) (y : Y.obj c),
    (X.obj c').face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ (coh u y) =
      (X.res u).map 0 (pt c y)
  coh_tgt : ∀ {c' c : C.Obj} (u : C.Hom c' c) (y : Y.obj c),
    (X.obj c').face ⟨0, Nat.zero_lt_succ 1⟩ (coh u y) = pt c' (Y.map u y)
  coh2 : ∀ {c'' c' c : C.Obj} (_ : C.Hom c'' c') (_ : C.Hom c' c) (_ : Y.obj c),
    (X.obj c'').obj 2
  coh2_d2 : ∀ {c'' c' c : C.Obj} (v : C.Hom c'' c') (u : C.Hom c' c) (y : Y.obj c),
    (X.obj c'').face ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩ (coh2 v u y) =
      (X.res v).map 1 (coh u y)
  coh2_d0 : ∀ {c'' c' c : C.Obj} (v : C.Hom c'' c') (u : C.Hom c' c) (y : Y.obj c),
    (X.obj c'').face ⟨0, Nat.zero_lt_succ 2⟩ (coh2 v u y) = coh v (Y.map u y)
  coh2_d1 : ∀ {c'' c' c : C.Obj} (v : C.Hom c'' c') (u : C.Hom c' c) (y : Y.obj c),
    (X.obj c'').face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ (coh2 v u y) =
      coh (C.comp v u) y

/-- Homotopy of homotopy-coherent cones `α → β`. -/
def HoConeRel {C : SmallCat} (Y : Presheaf C) (X : SimplicialPresheaf C)
    (α β : HoCone Y X) : Prop :=
  ∃ (edge : ∀ c : C.Obj, Y.obj c → (X.obj c).obj 1),
    (∀ c y, (X.obj c).face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ (edge c y) = α.pt c y) ∧
    (∀ c y, (X.obj c).face ⟨0, Nat.zero_lt_succ 1⟩ (edge c y) = β.pt c y) ∧
    (∀ {c' c : C.Obj} (u : C.Hom c' c) (y : Y.obj c),
      ∃ (σ0 σ1 : (X.obj c').obj 2),
        (X.obj c').face ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩ σ0 = α.coh u y ∧
        (X.obj c').face ⟨0, Nat.zero_lt_succ 2⟩ σ0 = edge c' (Y.map u y) ∧
        (X.obj c').face ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩ σ1 =
          (X.res u).map 1 (edge c y) ∧
        (X.obj c').face ⟨0, Nat.zero_lt_succ 2⟩ σ1 = β.coh u y ∧
        (X.obj c').face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ σ0 =
          (X.obj c').face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ σ1)

/-- Connected components `π₀` of the homotopy-coherent cone space. -/
def HoConePi0 {C : SmallCat} (Y : Presheaf C) (X : SimplicialPresheaf C) : Type :=
  Quot (HoConeRel Y X)

/-- Embedding a strict natural transformation `η : Y → X_0` as a homotopy-coherent cone. -/
def strictToHoCone {C : SmallCat} (Y : Presheaf C) (X : SimplicialPresheaf C)
    (η : (NaiveMapSpace Y X).obj 0) : HoCone Y X where
  pt c y := η.app c y
  coh u y := (X.obj _).degen ⟨0, Nat.zero_lt_succ 0⟩ (η.app _ (Y.map u y))
  coh_src u y := by
    have hnat := η.naturality u y
    exact ((X.obj _).face_degen_eq_right ⟨0, Nat.zero_lt_succ 0⟩ _).trans hnat.symm
  coh_tgt u y := (X.obj _).face_degen_eq_left ⟨0, Nat.zero_lt_succ 0⟩ _
  coh2 v u y := (X.obj _).degen ⟨0, Nat.zero_lt_succ 1⟩
    ((X.obj _).degen ⟨0, Nat.zero_lt_succ 0⟩ (η.app _ (Y.map (C.comp v u) y)))
  coh2_d2 v u y := by
    have hgt := (X.obj _).face_degen_gt (n := 0) ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
      ⟨0, Nat.zero_lt_succ 0⟩ (Nat.zero_lt_succ 0)
      ((X.obj _).degen ⟨0, Nat.zero_lt_succ 0⟩ (η.app _ (Y.map (C.comp v u) y)))
    have hr := (X.obj _).face_degen_eq_right ⟨0, Nat.zero_lt_succ 0⟩ (η.app _ (Y.map (C.comp v u) y))
    have hnat := η.naturality v (Y.map u y)
    have hres := (X.res v).map_degen ⟨0, Nat.zero_lt_succ 0⟩ (η.app _ (Y.map u y))
    have hcomp := Y.map_comp v u y
    exact hgt.trans ((congrArg ((X.obj _).degen ⟨0, Nat.zero_lt_succ 0⟩)
      (hr.trans (by rw [hcomp]; exact hnat.symm))).trans hres.symm)
  coh2_d0 v u y := by
    have hl := (X.obj _).face_degen_eq_left ⟨0, Nat.zero_lt_succ 1⟩
      ((X.obj _).degen ⟨0, Nat.zero_lt_succ 0⟩ (η.app _ (Y.map (C.comp v u) y)))
    exact hl.trans (congrArg (fun z => (X.obj _).degen ⟨0, Nat.zero_lt_succ 0⟩ (η.app _ z))
      (Y.map_comp v u y))
  coh2_d1 v u y :=
    (X.obj _).face_degen_eq_right ⟨0, Nat.zero_lt_succ 1⟩
      ((X.obj _).degen ⟨0, Nat.zero_lt_succ 0⟩ (η.app _ (Y.map (C.comp v u) y)))

/-- Canonical comparison map `π₀(Map^{naive}(Y, X)) → HoConePi0 Y X`. -/
def naiveToHoConePi0 {C : SmallCat} (Y : Presheaf C) (X : SimplicialPresheaf C) :
    Pi0 (NaiveMapSpace Y X) → HoConePi0 Y X :=
  Quot.lift (fun η => Quot.mk (HoConeRel Y X) (strictToHoCone Y X η)) (fun η0 η1 h => by
    obtain ⟨H, h1, h0⟩ := h
    apply Quot.sound
    refine ⟨fun c y => H.app c y,
      fun c y => congrFun (congrArg (fun f => f.app c) h1) y,
      fun c y => congrFun (congrArg (fun f => f.app c) h0) y,
      fun {c' c} u y => ?_⟩
    refine ⟨(X.obj c').degen ⟨0, Nat.zero_lt_succ 1⟩ (H.app c' (Y.map u y)),
      (X.obj c').degen ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ (H.app c' (Y.map u y)),
      ?_, ?_, ?_, ?_, ?_⟩
    · have hgt := (X.obj c').face_degen_gt (n := 0) ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
        ⟨0, Nat.zero_lt_succ 0⟩ (Nat.zero_lt_succ 0) (H.app c' (Y.map u y))
      exact hgt.trans (congrArg ((X.obj c').degen ⟨0, Nat.zero_lt_succ 0⟩)
        (congrFun (congrArg (fun f => f.app c') h1) (Y.map u y)))
    · exact (X.obj c').face_degen_eq_left ⟨0, Nat.zero_lt_succ 1⟩ (H.app c' (Y.map u y))
    · exact ((X.obj c').face_degen_eq_right ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
        (H.app c' (Y.map u y))).trans (H.naturality u y).symm
    · have hlt := (X.obj c').face_degen_lt (n := 0) ⟨0, Nat.zero_lt_succ 1⟩
        ⟨0, Nat.zero_lt_succ 0⟩ (Nat.le_refl 0) (H.app c' (Y.map u y))
      exact hlt.trans (congrArg ((X.obj c').degen ⟨0, Nat.zero_lt_succ 0⟩)
        (congrFun (congrArg (fun f => f.app c') h0) (Y.map u y)))
    · exact ((X.obj c').face_degen_eq_right ⟨0, Nat.zero_lt_succ 1⟩ (H.app c' (Y.map u y))).trans
        ((X.obj c').face_degen_eq_left ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
          (H.app c' (Y.map u y))).symm)

/-- Objects of the homotopy pullback `S ×^h_T X`: triples `(s, x, e)` with `e : f(s) → p(x)` in `T`. -/
structure HoPullbackObj {S X T : SimplicialSet}
    (f : SimplicialMap S T) (p : SimplicialMap X T) where
  s : S.obj 0
  x : X.obj 0
  edge : T.obj 1
  src : T.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ edge = f.map 0 s
  tgt : T.face ⟨0, Nat.zero_lt_succ 1⟩ edge = p.map 0 x

/-- 1-morphisms in the homotopy pullback `S ×^h_T X`. -/
def HoPullbackEdge {S X T : SimplicialSet}
    (f : SimplicialMap S T) (p : SimplicialMap X T)
    (u v : HoPullbackObj f p) : Prop :=
  ∃ (eS : S.obj 1) (eX : X.obj 1) (σ0 σ1 : T.obj 2),
    S.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ eS = u.s ∧
    S.face ⟨0, Nat.zero_lt_succ 1⟩ eS = v.s ∧
    X.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ eX = u.x ∧
    X.face ⟨0, Nat.zero_lt_succ 1⟩ eX = v.x ∧
    T.face ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩ σ0 = u.edge ∧
    T.face ⟨0, Nat.zero_lt_succ 2⟩ σ0 = p.map 1 eX ∧
    T.face ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩ σ1 = f.map 1 eS ∧
    T.face ⟨0, Nat.zero_lt_succ 2⟩ σ1 = v.edge ∧
    T.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ σ0 =
      T.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ σ1

/-- Connected components `π₀(S ×^h_T X)` of the homotopy pullback. -/
def HoPullbackPi0 {S X T : SimplicialSet}
    (f : SimplicialMap S T) (p : SimplicialMap X T) : Type :=
  Quot (HoPullbackEdge f p)

/-- Canonical comparison map `π₀(S ×_T X) → π₀(S ×^h_T X)`. -/
def strictToHoPullbackPi0 {S X T : SimplicialSet}
    (f : SimplicialMap S T) (p : SimplicialMap X T) :
    Pi0 (PullbackSSet f p) → HoPullbackPi0 f p :=
  Quot.lift
    (fun w => Quot.mk (HoPullbackEdge f p)
      ⟨w.val.1, w.val.2, T.degen ⟨0, Nat.zero_lt_succ 0⟩ (f.map 0 w.val.1),
        T.face_degen_eq_right ⟨0, Nat.zero_lt_succ 0⟩ _,
        (T.face_degen_eq_left ⟨0, Nat.zero_lt_succ 0⟩ _).trans w.property⟩)
    (fun w1 w2 h => by
      obtain ⟨e, he1, he0⟩ := h
      apply Quot.sound
      refine ⟨e.val.1, e.val.2,
        T.degen ⟨0, Nat.zero_lt_succ 1⟩ (f.map 1 e.val.1),
        T.degen ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ (f.map 1 e.val.1),
        congrArg (fun z => z.val.1) he1,
        congrArg (fun z => z.val.1) he0,
        congrArg (fun z => z.val.2) he1,
        congrArg (fun z => z.val.2) he0,
        ?_, ?_, ?_, ?_, ?_⟩
      · have hgt := T.face_degen_gt (n := 0) ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
          ⟨0, Nat.zero_lt_succ 0⟩ (Nat.zero_lt_succ 0) (f.map 1 e.val.1)
        exact hgt.trans (congrArg (T.degen ⟨0, Nat.zero_lt_succ 0⟩)
          ((f.map_face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ e.val.1).symm.trans
            (congrArg (f.map 0) (congrArg (fun z => z.val.1) he1))))
      · exact (T.face_degen_eq_left ⟨0, Nat.zero_lt_succ 1⟩ (f.map 1 e.val.1)).trans e.property
      · exact T.face_degen_eq_right ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ (f.map 1 e.val.1)
      · have hlt := T.face_degen_lt (n := 0) ⟨0, Nat.zero_lt_succ 1⟩
          ⟨0, Nat.zero_lt_succ 0⟩ (Nat.le_refl 0) (f.map 1 e.val.1)
        exact hlt.trans (congrArg (T.degen ⟨0, Nat.zero_lt_succ 0⟩)
          ((f.map_face ⟨0, Nat.zero_lt_succ 1⟩ e.val.1).symm.trans
            (congrArg (f.map 0) (congrArg (fun z => z.val.1) he0))))
      · exact (T.face_degen_eq_right ⟨0, Nat.zero_lt_succ 1⟩ (f.map 1 e.val.1)).trans
          (T.face_degen_eq_left ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ (f.map 1 e.val.1)).symm)

/-- Objects of the span/cospan index category `{a ← c → b}`. -/
inductive CospanObj : Type where
  | c : CospanObj
  | a : CospanObj
  | b : CospanObj

/-- Morphisms of `CospanCat`: identities plus `u : c → a` and `v : c → b`. -/
inductive CospanHom : CospanObj → CospanObj → Type where
  | id : ∀ x : CospanObj, CospanHom x x
  | u : CospanHom CospanObj.c CospanObj.a
  | v : CospanHom CospanObj.c CospanObj.b

/-- The cospan category `CospanCat` with objects `c, a, b` and morphisms `u : c → a`, `v : c → b`. -/
def CospanCat : SmallCat where
  Obj := CospanObj
  Hom := CospanHom
  id := CospanHom.id
  comp {x y z} f g :=
    match x, y, z, f, g with
    | _, _, _, CospanHom.id _, g => g
    | _, _, _, f, CospanHom.id _ => f
  id_comp f := rfl
  comp_id f := by cases f <;> rfl
  comp_assoc f g h := by cases f <;> cases g <;> cases h <;> rfl

/-- Objects of `ConeCat`: `CospanCat` plus a cocone apex `d`. -/
inductive ConeObj : Type where
  | c : ConeObj
  | a : ConeObj
  | b : ConeObj
  | d : ConeObj

/-- Morphisms of `ConeCat`: `CospanCat` plus unique maps from `c, a, b` to `d`. -/
inductive ConeHom : ConeObj → ConeObj → Type where
  | id : ∀ x : ConeObj, ConeHom x x
  | u : ConeHom ConeObj.c ConeObj.a
  | v : ConeHom ConeObj.c ConeObj.b
  | cd : ConeHom ConeObj.c ConeObj.d
  | ad : ConeHom ConeObj.a ConeObj.d
  | bd : ConeHom ConeObj.b ConeObj.d

/-- The cone category `ConeCat` extending `CospanCat` with a terminal cocone apex `d`. -/
def ConeCat : SmallCat where
  Obj := ConeObj
  Hom := ConeHom
  id := ConeHom.id
  comp {x y z} f g :=
    match x, y, z, f, g with
    | _, _, _, ConeHom.id _, g => g
    | _, _, _, f, ConeHom.id _ => f
    | _, _, _, ConeHom.u, ConeHom.ad => ConeHom.cd
    | _, _, _, ConeHom.v, ConeHom.bd => ConeHom.cd
  id_comp f := rfl
  comp_id f := by cases f <;> rfl
  comp_assoc f g h := by cases f <;> cases g <;> cases h <;> rfl

/-- The fully faithful inclusion `k : CospanCat ↪ ConeCat`. -/
def cospanToCone : Functor CospanCat ConeCat where
  obj x :=
    match x with
    | CospanObj.c => ConeObj.c
    | CospanObj.a => ConeObj.a
    | CospanObj.b => ConeObj.b
  map {x y} f :=
    match x, y, f with
    | _, _, CospanHom.id CospanObj.c => ConeHom.id ConeObj.c
    | _, _, CospanHom.id CospanObj.a => ConeHom.id ConeObj.a
    | _, _, CospanHom.id CospanObj.b => ConeHom.id ConeObj.b
    | _, _, CospanHom.u => ConeHom.u
    | _, _, CospanHom.v => ConeHom.v
  map_id x := by cases x <;> rfl
  map_comp {x _ _} f g := by cases f <;> cases g <;> (try cases x) <;> rfl

/-- The terminal simplicial set `Δ⁰`. -/
def Delta0 : SimplicialSet where
  obj _ := PUnit
  face _ _ := PUnit.unit
  degen _ _ := PUnit.unit
  face_face _ _ _ _ := rfl
  face_degen_lt _ _ _ _ := rfl
  face_degen_eq_left _ _ := rfl
  face_degen_eq_right _ _ := rfl
  face_degen_gt _ _ _ _ := rfl

/-- Coface map `δ^i : Fin (n + 1) → Fin (n + 2)` skipping `i`. -/
def coface {n : Nat} (i : Fin (n + 2)) (u : Fin (n + 1)) : Fin (n + 2) :=
  if u.val < i.val then ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩
  else ⟨u.val + 1, Nat.succ_lt_succ u.isLt⟩

/-- Codegeneracy map `σ^i : Fin (n + 2) → Fin (n + 1)` collapsing `i` and `i + 1`. -/
def codegen {n : Nat} (i : Fin (n + 1)) (u : Fin (n + 2)) : Fin (n + 1) :=
  if h : u.val ≤ i.val then ⟨u.val, Nat.lt_of_le_of_lt h i.isLt⟩
  else ⟨u.val - 1, by omega⟩

/-- The nerve of the indiscrete groupoid on `Bool`: a contractible Kan complex with 2 vertices. -/
def IndiscreteBool : SimplicialSet where
  obj n := Fin (n + 1) → Bool
  face i s u := s (coface i u)
  degen i s u := s (codegen i u)
  face_face i j hij s := funext fun u => congrArg s (by
    apply Fin.ext
    simp only [coface, Fin.val_succ, Fin.val_castSucc]
    repeat (any_goals (split; all_goals dsimp only at *))
    all_goals omega)
  face_degen_lt i j hij s := funext fun u => congrArg s (by
    apply Fin.ext
    simp only [coface, codegen, Fin.val_succ, Fin.val_castSucc]
    repeat (any_goals (split; all_goals dsimp only at *))
    all_goals omega)
  face_degen_eq_left i s := funext fun u => congrArg s (by
    apply Fin.ext
    simp only [coface, codegen, Fin.val_castSucc]
    repeat (any_goals (split; all_goals dsimp only at *))
    all_goals omega)
  face_degen_eq_right i s := funext fun u => congrArg s (by
    apply Fin.ext
    simp only [coface, codegen, Fin.val_succ]
    repeat (any_goals (split; all_goals dsimp only at *))
    all_goals omega)
  face_degen_gt i j hij s := funext fun u => congrArg s (by
    apply Fin.ext
    simp only [coface, codegen, Fin.val_succ, Fin.val_castSucc]
    repeat (any_goals (split; all_goals dsimp only at *))
    all_goals omega)

/-- Objectwise Kan simplicial presheaf on `CospanCat`:
    `a ↦ Δ⁰`, `b ↦ Δ⁰`, `c ↦ IndiscreteBool`, with `u ↦ const false` and `v ↦ const true`. -/
def CounterX : SimplicialPresheaf CospanCat where
  obj x :=
    match x with
    | CospanObj.c => IndiscreteBool
    | CospanObj.a => Delta0
    | CospanObj.b => Delta0
  res {x y} f :=
    match x, y, f with
    | _, _, CospanHom.id _ =>
      { map := fun _ s => s, map_face := fun _ _ => rfl, map_degen := fun _ _ => rfl }
    | _, _, CospanHom.u =>
      { map := fun _ _ _ => false, map_face := fun _ _ => rfl, map_degen := fun _ _ => rfl }
    | _, _, CospanHom.v =>
      { map := fun _ _ _ => true, map_face := fun _ _ => rfl, map_degen := fun _ _ => rfl }
  res_id x _ _ := by cases x <;> rfl
  res_comp f g _ _ := by cases f <;> cases g <;> rfl

/--
Main Theorem (MO 175782): Criteria for computing the simplicial mapping space from a
presheaf of sets `Y` to a simplicial presheaf `X` naively via `Hom(Y, X_n)`.

1. **Representables & Coproducts of Representables**: For any representable `y(c)` or
   coproduct of representables `Y = ∐_i y(c_i)`, `NaiveMapSpace Y X` is isomorphic to
   `X(c)` (resp. `∏_i X(c_i)`), is a Kan complex when `X` is objectwise Kan, and
   `naiveToHoConePi0 Y X` is a bijection.
2. **Right Kan Extension Identification**: For any functor `k : C → D` and `d : D.Obj`,
   `NaiveMapSpace (restrictPSh k (yoneda D d)) X` is isomorphic to `(rightKanSSet k X).obj d`.
3. **Fully Faithful Essential Image**: If `k : C ↪ D` is fully faithful and `d = k(c₀)`,
   `NaiveMapSpace (restrictPSh k (yoneda D (k.obj c₀))) X` is isomorphic to `X(c₀)` and
   `naiveToHoConePi0` is a bijection (no fibrancy beyond objectwise Kan is needed).
4. **Checkable Fibrancy Criterion for Pushouts of Representables**: For `Y = y(a) ⨿_{y(c)} y(b)`
   along `u : c → a`, `v : c → b`, `NaiveMapSpace Y X` is isomorphic to
   `PullbackSSet (X.res u) (X.res v)`; if `X` is objectwise Kan and `X.res v` is a Kan
   fibration, then `NaiveMapSpace Y X` is a Kan complex and
   `strictToHoPullbackPi0 (X.res u) (X.res v)` is a bijection.
5. **Sharp Counterexample**: For the fully faithful inclusion `cospanToCone : CospanCat ↪ ConeCat`
   and the objectwise Kan simplicial presheaf `CounterX`, the naive mapping space
   `NaiveMapSpace (restrictPSh cospanToCone (yoneda ConeCat ConeObj.d)) CounterX` is empty
   in every degree, whereas `HoPullbackPi0 (CounterX.res CospanHom.u) (CounterX.res CospanHom.v)`
   is non-empty with all elements equal.
-/
theorem main :
    (∀ (C : SmallCat) (X : SimplicialPresheaf C),
      (∀ c : C.Obj,
        IsSimplicialIso (NaiveMapSpace (yoneda C c) X) (X.obj c)) ∧
      (∀ (I : Type) (ci : I → C.Obj),
        IsSimplicialIso (NaiveMapSpace (coprodRep C I ci) X) (ProdSSet I (fun i => X.obj (ci i))) ∧
        (IsObjectwiseKan X → IsKanComplex (NaiveMapSpace (coprodRep C I ci) X)) ∧
        (∃ inv : HoConePi0 (coprodRep C I ci) X → Pi0 (NaiveMapSpace (coprodRep C I ci) X),
          (∀ a, inv (naiveToHoConePi0 (coprodRep C I ci) X a) = a) ∧
          (∀ b, naiveToHoConePi0 (coprodRep C I ci) X (inv b) = b)))) ∧
    (∀ (C D : SmallCat) (k : Functor C D) (X : SimplicialPresheaf C) (d : D.Obj),
      IsSimplicialIso (NaiveMapSpace (restrictPSh k (yoneda D d)) X)
        ((rightKanSSet k X).obj d)) ∧
    (∀ (C D : SmallCat) (k : Functor C D) (_ : IsFullyFaithful k)
      (X : SimplicialPresheaf C) (c0 : C.Obj),
      IsSimplicialIso (NaiveMapSpace (restrictPSh k (yoneda D (k.obj c0))) X) (X.obj c0) ∧
      (∃ inv : HoConePi0 (restrictPSh k (yoneda D (k.obj c0))) X →
          Pi0 (NaiveMapSpace (restrictPSh k (yoneda D (k.obj c0))) X),
        (∀ a, inv (naiveToHoConePi0 (restrictPSh k (yoneda D (k.obj c0))) X a) = a) ∧
        (∀ b, naiveToHoConePi0 (restrictPSh k (yoneda D (k.obj c0))) X (inv b) = b))) ∧
    (∀ (C : SmallCat) {c a b : C.Obj} (u : C.Hom c a) (v : C.Hom c b)
      (X : SimplicialPresheaf C),
      IsSimplicialIso (NaiveMapSpace (PushoutRep C u v) X)
        (PullbackSSet (X.res u) (X.res v)) ∧
      (IsObjectwiseKan X → IsKanFibration (X.res v) →
        IsKanComplex (NaiveMapSpace (PushoutRep C u v) X) ∧
        ∃ inv : HoPullbackPi0 (X.res u) (X.res v) →
            Pi0 (PullbackSSet (X.res u) (X.res v)),
          (∀ x, inv (strictToHoPullbackPi0 (X.res u) (X.res v) x) = x) ∧
          (∀ y, strictToHoPullbackPi0 (X.res u) (X.res v) (inv y) = y))) ∧
    (IsFullyFaithful cospanToCone ∧
      IsObjectwiseKan CounterX ∧
      (∀ n : Nat,
        (NaiveMapSpace (restrictPSh cospanToCone (yoneda ConeCat ConeObj.d)) CounterX).obj n →
          False) ∧
      (∃ p : HoPullbackPi0 (CounterX.res CospanHom.u) (CounterX.res CospanHom.v),
        ∀ q : HoPullbackPi0 (CounterX.res CospanHom.u) (CounterX.res CospanHom.v), q = p)) := by
  sorry

end OMA.S_mo_175782
