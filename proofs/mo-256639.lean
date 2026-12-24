import OMAStatements.S_mo_256639

open OMA.S_mo_256639

namespace W3_mo_256639

/-! ### Extensionality helpers -/

private theorem simplexMap_ext {m n : Nat} {α β : SimplexMap m n}
    (h : ∀ i, α.toFun i = β.toFun i) : α = β := by
  cases α; cases β
  congr 1
  funext i
  exact h i

private theorem catFunctor_ext {C D : SmallCat} {F G : CatFunctor C D}
    (hobj : F.obj = G.obj)
    (hmap : ∀ {x y : C.Obj} (f : C.Hom x y), HEq (F.map f) (G.map f)) : F = G := by
  cases F with
  | mk Fo Fm Fmi Fmc =>
    cases G with
    | mk Go Gm Gmi Gmc =>
      dsimp only at hobj hmap
      subst hobj
      have hm : @Fm = @Gm := by
        funext x y f
        exact eq_of_heq (hmap f)
      subst hm
      rfl

private theorem relFunctor_ext {A B : RelCat} {F G : RelFunctor A B}
    (h : F.toFunctor = G.toFunctor) : F = G := by
  cases F; cases G
  dsimp only at h
  subst h
  rfl

private theorem simpFunctor_ext {X Y : SimpCat} {F G : SimpFunctor X Y}
    (hobj : F.obj = G.obj)
    (hmap : ∀ {n : Nat} {x y : X.Obj} (f : X.Hom n x y), HEq (F.map f) (G.map f)) : F = G := by
  cases F with
  | mk Fo Fm Fmi Fmc Fmr =>
    cases G with
    | mk Go Gm Gmi Gmc Gmr =>
      dsimp only at hobj hmap
      subst hobj
      have hm : @Fm = @Gm := by
        funext n x y f
        exact eq_of_heq (hmap f)
      subst hm
      rfl

private theorem rObj_ext {A : RelCat} {a b : RObj A}
    (hobj : a.obj = b.obj)
    (hmap : ∀ {m n : Nat} (α : SimplexMap n m), HEq (a.map α) (b.map α)) : a = b := by
  cases a with
  | mk ao am amw ami amc =>
    cases b with
    | mk bo bm bmw bmi bmc =>
      dsimp only at hobj hmap
      subst hobj
      have hm : @am = @bm := by
        funext m n α
        exact eq_of_heq (hmap α)
      subst hm
      rfl

private theorem rHom_ext {A : RelCat} {n : Nat} {a b : RObj A} {u v : RHom A n a b}
    (h : ∀ {k : Nat} (σ : SimplexMap k n), u.app σ = v.app σ) : u = v := by
  cases u; cases v
  congr 1
  funext k σ
  exact h σ

private theorem rHom_heq {A : RelCat} {n : Nat} {a1 a2 b1 b2 : RObj A}
    (ha : a1 = a2) (hb : b1 = b2) (u : RHom A n a1 b1) (v : RHom A n a2 b2)
    (h : ∀ {k : Nat} (σ : SimplexMap k n), HEq (u.app σ) (v.app σ)) : HEq u v := by
  subst ha
  subst hb
  exact heq_of_eq (rHom_ext (fun σ => eq_of_heq (h σ)))

private theorem relFunctor_id_comp {A B : RelCat} (F : RelFunctor A B) :
    RelFunctor.comp (RelFunctor.id B) F = F := by
  apply relFunctor_ext
  apply catFunctor_ext rfl
  intro x y f; rfl

private theorem relFunctor_comp_id {A B : RelCat} (F : RelFunctor A B) :
    RelFunctor.comp F (RelFunctor.id A) = F := by
  apply relFunctor_ext
  apply catFunctor_ext rfl
  intro x y f; rfl

private theorem relFunctor_comp_assoc {A B C D : RelCat}
    (H : RelFunctor C D) (G : RelFunctor B C) (F : RelFunctor A B) :
    RelFunctor.comp (RelFunctor.comp H G) F = RelFunctor.comp H (RelFunctor.comp G F) := by
  apply relFunctor_ext
  apply catFunctor_ext rfl
  intro x y f; rfl

private theorem simpFunctor_id_comp {X Y : SimpCat} (F : SimpFunctor X Y) :
    SimpFunctor.comp (SimpFunctor.id Y) F = F := by
  apply simpFunctor_ext rfl
  intro n x y f; rfl

private theorem simpFunctor_comp_id {X Y : SimpCat} (F : SimpFunctor X Y) :
    SimpFunctor.comp F (SimpFunctor.id X) = F := by
  apply simpFunctor_ext rfl
  intro n x y f; rfl

private theorem simpFunctor_comp_assoc {W X Y Z : SimpCat}
    (H : SimpFunctor Y Z) (G : SimpFunctor X Y) (F : SimpFunctor W X) :
    SimpFunctor.comp (SimpFunctor.comp H G) F = SimpFunctor.comp H (SimpFunctor.comp G F) := by
  apply simpFunctor_ext rfl
  intro n x y f; rfl

/-! ### Part 1: Strict functoriality of `relMapOfSimp` -/

private theorem relMapOfSimp_id (X : SimpCat) :
    relMapOfSimp (SimpFunctor.id X) = RelFunctor.id (relCatOfSimp X) := by
  apply relFunctor_ext
  apply catFunctor_ext
  · funext a; cases a; rfl
  · intro a b f
    cases a; cases b; cases f
    rfl

private theorem relMapOfSimp_comp {X Y Z : SimpCat} (G : SimpFunctor Y Z) (F : SimpFunctor X Y) :
    relMapOfSimp (SimpFunctor.comp G F) =
      RelFunctor.comp (relMapOfSimp G) (relMapOfSimp F) := by
  apply relFunctor_ext
  apply catFunctor_ext rfl
  intro a b f; rfl

/-! ### Part 2: `Rel ⊣ R` and uniqueness of left adjoints -/

private def relToRight {X : SimpCat} {A : RelCat} (F : RelFunctor (relCatOfSimp X) A) :
    SimpFunctor X (rightAdjOfRel A) where
  obj := fun x =>
    { obj := fun n => F.toFunctor.obj (n, x)
      map := fun {m n} α => F.toFunctor.map (x := (m, x)) (y := (n, x)) (α, X.id n x)
      map_W := fun {m n} α => F.map_W (RelW.cart m n x α)
      map_id := fun n => F.toFunctor.map_id (n, x)
      map_comp := fun {k m n} α β => by
        refine Eq.trans ?_ (F.toFunctor.map_comp
          (x := (m, x)) (y := (n, x)) (z := (k, x)) (β, X.id k x) (α, X.id n x))
        show F.toFunctor.map (x := (m, x)) (y := (k, x)) (SimplexMap.comp α β, X.id k x) =
             F.toFunctor.map (x := (m, x)) (y := (k, x))
               (SimplexMap.comp α β, X.comp (X.id k x) (X.reindex β (X.id n x)))
        rw [X.reindex_map_id, X.id_comp] }
  map := fun {n x y} f =>
    { app := fun {k} σ =>
        F.toFunctor.map (x := (k, x)) (y := (k, y)) (SimplexMap.id k, X.reindex σ f)
      nat := fun {j k} σ β => by
        refine Eq.trans
          (F.toFunctor.map_comp (x := (k, x)) (y := (j, x)) (z := (j, y))
            (SimplexMap.id j, X.reindex (SimplexMap.comp σ β) f) (β, X.id j x)).symm
          (Eq.trans ?_
            (F.toFunctor.map_comp (x := (k, x)) (y := (k, y)) (z := (j, y))
              (β, X.id j y) (SimplexMap.id k, X.reindex σ f)))
        show F.toFunctor.map (x := (k, x)) (y := (j, y))
               (SimplexMap.comp β (SimplexMap.id j),
                X.comp (X.reindex (SimplexMap.comp σ β) f) (X.reindex (SimplexMap.id j) (X.id j x))) =
             F.toFunctor.map (x := (k, x)) (y := (j, y))
               (SimplexMap.comp (SimplexMap.id k) β,
                X.comp (X.id j y) (X.reindex β (X.reindex σ f)))
        rw [X.reindex_id, X.comp_id, X.id_comp, X.reindex_comp]
        rfl }
  map_id := fun n x => by
    apply rHom_ext
    intro k σ
    show F.toFunctor.map (x := (k, x)) (y := (k, x)) (SimplexMap.id k, X.reindex σ (X.id n x)) =
         A.cat.id (F.toFunctor.obj (k, x))
    rw [X.reindex_map_id]
    exact F.toFunctor.map_id (k, x)
  map_comp := fun {n x y z} g f => by
    apply rHom_ext
    intro k σ
    refine Eq.trans ?_ (F.toFunctor.map_comp
      (x := (k, x)) (y := (k, y)) (z := (k, z))
      (SimplexMap.id k, X.reindex σ g) (SimplexMap.id k, X.reindex σ f))
    show F.toFunctor.map (x := (k, x)) (y := (k, z)) (SimplexMap.id k, X.reindex σ (X.comp g f)) =
         F.toFunctor.map (x := (k, x)) (y := (k, z))
           (SimplexMap.comp (SimplexMap.id k) (SimplexMap.id k),
            X.comp (X.reindex σ g) (X.reindex (SimplexMap.id k) (X.reindex σ f)))
    rw [X.reindex_id, X.reindex_map_comp]
    rfl
  map_reindex := fun {m n x y} α f => by
    apply rHom_ext
    intro k ρ
    show F.toFunctor.map (x := (k, x)) (y := (k, y)) (SimplexMap.id k, X.reindex ρ (X.reindex α f)) =
         F.toFunctor.map (x := (k, x)) (y := (k, y)) (SimplexMap.id k, X.reindex (SimplexMap.comp α ρ) f)
    rw [X.reindex_comp]

private def relToLeft {X : SimpCat} {A : RelCat} (G : SimpFunctor X (rightAdjOfRel A)) :
    RelFunctor (relCatOfSimp X) A where
  toFunctor :=
    { obj := fun a => (G.obj a.2).obj a.1
      map := fun {a b} af =>
        A.cat.comp ((G.map af.2).app (SimplexMap.id b.1)) ((G.obj a.2).map af.1)
      map_id := fun a => by
        show A.cat.comp ((G.map (X.id a.1 a.2)).app (SimplexMap.id a.1))
               ((G.obj a.2).map (SimplexMap.id a.1)) = A.cat.id ((G.obj a.2).obj a.1)
        rw [G.map_id, (G.obj a.2).map_id]
        exact A.cat.id_comp _
      map_comp := fun {a b c} bg af => by
        show A.cat.comp ((G.map (X.comp bg.2 (X.reindex bg.1 af.2))).app (SimplexMap.id c.1))
               ((G.obj a.2).map (SimplexMap.comp af.1 bg.1)) =
             A.cat.comp
               (A.cat.comp ((G.map bg.2).app (SimplexMap.id c.1)) ((G.obj b.2).map bg.1))
               (A.cat.comp ((G.map af.2).app (SimplexMap.id b.1)) ((G.obj a.2).map af.1))
        rw [G.map_comp, G.map_reindex, (G.obj a.2).map_comp]
        show A.cat.comp
               (A.cat.comp ((G.map bg.2).app (SimplexMap.id c.1))
                 ((G.map af.2).app (SimplexMap.comp bg.1 (SimplexMap.id c.1))))
               (A.cat.comp ((G.obj a.2).map bg.1) ((G.obj a.2).map af.1)) =
             A.cat.comp
               (A.cat.comp ((G.map bg.2).app (SimplexMap.id c.1)) ((G.obj b.2).map bg.1))
               (A.cat.comp ((G.map af.2).app (SimplexMap.id b.1)) ((G.obj a.2).map af.1))
        have hnat := (G.map af.2).nat (SimplexMap.id b.1) bg.1
        have hcomp : SimplexMap.comp bg.1 (SimplexMap.id c.1) =
                     SimplexMap.comp (SimplexMap.id b.1) bg.1 := rfl
        rw [hcomp, ← A.cat.assoc, A.cat.assoc ((G.map bg.2).app (SimplexMap.id c.1)), hnat]
        rw [← A.cat.assoc, A.cat.assoc] }
  map_W := fun {a b f} hf => by
    cases hf with
    | cart m n x α =>
      show A.W (A.cat.comp ((G.map (X.id n x)).app (SimplexMap.id n)) ((G.obj x).map α))
      rw [G.map_id]
      show A.W (A.cat.comp (A.cat.id ((G.obj x).obj n)) ((G.obj x).map α))
      rw [A.cat.id_comp]
      exact (G.obj x).map_W α

private def relLeftAdjoint : LeftAdjointToR where
  obj := relCatOfSimp
  map := @relMapOfSimp
  map_id := relMapOfSimp_id
  map_comp := @relMapOfSimp_comp
  toRight := @relToRight
  toLeft := @relToLeft
  left_inv := fun {X A} F => by
    apply relFunctor_ext
    apply catFunctor_ext
    · funext a; cases a; rfl
    · intro a b af
      cases a with
      | mk m x =>
        cases b with
        | mk n y =>
          cases af with
          | mk α f =>
            apply heq_of_eq
            refine Eq.trans (F.toFunctor.map_comp
              (x := (m, x)) (y := (n, x)) (z := (n, y))
              (SimplexMap.id n, X.reindex (SimplexMap.id n) f) (α, X.id n x)).symm ?_
            show F.toFunctor.map (x := (m, x)) (y := (n, y))
                   (SimplexMap.comp α (SimplexMap.id n),
                    X.comp (X.reindex (SimplexMap.id n) f) (X.reindex (SimplexMap.id n) (X.id n x))) =
                 F.toFunctor.map (x := (m, x)) (y := (n, y)) (α, f)
            rw [X.reindex_id, X.reindex_id, X.comp_id]
            rfl
  right_inv := fun {X A} G => by
    have hobj : (relToRight (relToLeft G)).obj = G.obj := by
      funext x
      apply rObj_ext
      · rfl
      · intro m n α
        apply heq_of_eq
        show A.cat.comp ((G.map (X.id n x)).app (SimplexMap.id n)) ((G.obj x).map α) =
             (G.obj x).map α
        rw [G.map_id]
        exact A.cat.id_comp _
    apply simpFunctor_ext hobj
    intro n x y f
    apply rHom_heq (congrFun hobj x) (congrFun hobj y)
    intro k σ
    apply heq_of_eq
    show A.cat.comp ((G.map (X.reindex σ f)).app (SimplexMap.id k))
           ((G.obj x).map (SimplexMap.id k)) = (G.map f).app σ
    rw [G.map_reindex, (G.obj x).map_id, A.cat.comp_id]
    rfl
  nat_left := fun {X Y A} H F => by
    have hobj : (relToRight (RelFunctor.comp F (relMapOfSimp H))).obj =
                (SimpFunctor.comp (relToRight F) H).obj := by
      funext x
      apply rObj_ext
      · rfl
      · intro m n α
        apply heq_of_eq
        show F.toFunctor.map (x := (m, H.obj x)) (y := (n, H.obj x)) (α, H.map (X.id n x)) =
             F.toFunctor.map (x := (m, H.obj x)) (y := (n, H.obj x)) (α, Y.id n (H.obj x))
        rw [H.map_id]
    apply simpFunctor_ext hobj
    intro n x y f
    apply rHom_heq (congrFun hobj x) (congrFun hobj y)
    intro k σ
    apply heq_of_eq
    show F.toFunctor.map (x := (k, H.obj x)) (y := (k, H.obj y))
           (SimplexMap.id k, H.map (X.reindex σ f)) =
         F.toFunctor.map (x := (k, H.obj x)) (y := (k, H.obj y))
           (SimplexMap.id k, Y.reindex σ (H.map f))
    rw [H.map_reindex]
  nat_right := fun {X A B} F K => by
    have hobj : (relToRight (RelFunctor.comp K F)).obj =
                (SimpFunctor.comp (rightAdjMap K) (relToRight F)).obj := by
      funext x
      apply rObj_ext
      · rfl
      · intro m n α; rfl
    apply simpFunctor_ext hobj
    intro n x y f
    apply rHom_heq (congrFun hobj x) (congrFun hobj y)
    intro k σ; rfl

private theorem leftAdjoint_unique_gen (L1 L2 : LeftAdjointToR) :
    ∃ iso : ∀ X : SimpCat, RelIso (L1.obj X) (L2.obj X),
      ∀ {X Y : SimpCat} (F : SimpFunctor X Y),
        RelFunctor.comp (iso Y).toFun (L1.map F) =
          RelFunctor.comp (L2.map F) (iso X).toFun := by
  let toF : ∀ X : SimpCat, RelFunctor (L1.obj X) (L2.obj X) :=
    fun X => L1.toLeft (L2.toRight (RelFunctor.id (L2.obj X)))
  let invF : ∀ X : SimpCat, RelFunctor (L2.obj X) (L1.obj X) :=
    fun X => L2.toLeft (L1.toRight (RelFunctor.id (L1.obj X)))
  have hleft : ∀ X : SimpCat, RelFunctor.comp (invF X) (toF X) = RelFunctor.id (L1.obj X) := by
    intro X
    have h1 : L1.toRight (RelFunctor.comp (invF X) (toF X)) =
              L1.toRight (RelFunctor.id (L1.obj X)) := by
      rw [L1.nat_right]
      show SimpFunctor.comp (rightAdjMap (invF X))
             (L1.toRight (L1.toLeft (L2.toRight (RelFunctor.id (L2.obj X))))) =
           L1.toRight (RelFunctor.id (L1.obj X))
      rw [L1.right_inv, ← L2.nat_right, relFunctor_comp_id, L2.right_inv]
    calc RelFunctor.comp (invF X) (toF X)
        = L1.toLeft (L1.toRight (RelFunctor.comp (invF X) (toF X))) := (L1.left_inv _).symm
      _ = L1.toLeft (L1.toRight (RelFunctor.id (L1.obj X))) := by rw [h1]
      _ = RelFunctor.id (L1.obj X) := L1.left_inv _
  have hright : ∀ X : SimpCat, RelFunctor.comp (toF X) (invF X) = RelFunctor.id (L2.obj X) := by
    intro X
    have h1 : L2.toRight (RelFunctor.comp (toF X) (invF X)) =
              L2.toRight (RelFunctor.id (L2.obj X)) := by
      rw [L2.nat_right]
      show SimpFunctor.comp (rightAdjMap (toF X))
             (L2.toRight (L2.toLeft (L1.toRight (RelFunctor.id (L1.obj X))))) =
           L2.toRight (RelFunctor.id (L2.obj X))
      rw [L2.right_inv, ← L1.nat_right, relFunctor_comp_id, L1.right_inv]
    calc RelFunctor.comp (toF X) (invF X)
        = L2.toLeft (L2.toRight (RelFunctor.comp (toF X) (invF X))) := (L2.left_inv _).symm
      _ = L2.toLeft (L2.toRight (RelFunctor.id (L2.obj X))) := by rw [h1]
      _ = RelFunctor.id (L2.obj X) := L2.left_inv _
  refine ⟨fun X => ⟨toF X, invF X, hleft X, hright X⟩, ?_⟩
  intro X Y F
  have h1 : L1.toRight (RelFunctor.comp (toF Y) (L1.map F)) =
            L1.toRight (RelFunctor.comp (L2.map F) (toF X)) := by
    rw [L1.nat_left, L1.nat_right]
    show SimpFunctor.comp (L1.toRight (L1.toLeft (L2.toRight (RelFunctor.id (L2.obj Y))))) F =
         SimpFunctor.comp (rightAdjMap (L2.map F))
           (L1.toRight (L1.toLeft (L2.toRight (RelFunctor.id (L2.obj X)))))
    rw [L1.right_inv, L1.right_inv, ← L2.nat_left, ← L2.nat_right]
    rw [relFunctor_id_comp, relFunctor_comp_id]
  calc RelFunctor.comp (toF Y) (L1.map F)
      = L1.toLeft (L1.toRight (RelFunctor.comp (toF Y) (L1.map F))) := (L1.left_inv _).symm
    _ = L1.toLeft (L1.toRight (RelFunctor.comp (L2.map F) (toF X))) := by rw [h1]
    _ = RelFunctor.comp (L2.map F) (toF X) := L1.left_inv _

private theorem leftAdjoint_unique (L : LeftAdjointToR) :
    ∃ iso : ∀ X : SimpCat, RelIso (L.obj X) (relCatOfSimp X),
      ∀ {X Y : SimpCat} (F : SimpFunctor X Y),
        RelFunctor.comp (iso Y).toFun (L.map F) =
          RelFunctor.comp (relMapOfSimp F) (iso X).toFun :=
  leftAdjoint_unique_gen L relLeftAdjoint

/-! ### Part 3: Compatibility with discrete categories -/

private def toZero (n : Nat) : SimplexMap n 0 where
  toFun := fun _ => ⟨0, Nat.zero_lt_one⟩
  mono := fun _ _ _ => Nat.le_refl 0

private def constZeroTo (n : Nat) : SimplexMap 0 n where
  toFun := fun _ => ⟨0, Nat.zero_lt_succ n⟩
  mono := fun _ _ _ => Nat.le_refl 0

private theorem isIdHom_eq {C : SmallCat} {x y : C.Obj} {f : C.Hom x y} (h : IsIdHom C f) :
    x = y ∧ HEq f (C.id x) := by
  cases h with
  | refl => exact ⟨rfl, HEq.rfl⟩

private def constToRMin (C : SmallCat) :
    SimpFunctor (constSimpCat C) (rightAdjOfRel (minRelCat C)) where
  obj := fun x =>
    { obj := fun _ => x
      map := fun _ => C.id x
      map_W := fun _ => IsIdHom.refl x
      map_id := fun _ => rfl
      map_comp := fun _ _ => (C.id_comp (C.id x)).symm }
  map := fun f =>
    { app := fun _ => f
      nat := fun _ _ => (C.comp_id f).trans (C.id_comp f).symm }
  map_id := fun _ _ => rfl
  map_comp := fun _ _ => rfl
  map_reindex := fun _ _ => rfl

private theorem rObj_min_eq {C : SmallCat} (a : RObj (minRelCat C)) :
    a = (constToRMin C).obj (a.obj 0) := by
  have hobj_a : a.obj = (fun _ : Nat => a.obj 0) := by
    funext n
    exact (isIdHom_eq (a.map_W (toZero n))).1.symm
  apply rObj_ext hobj_a
  intro m n α
  have hα := isIdHom_eq (a.map_W α)
  have hm : a.obj m = a.obj 0 := congrFun hobj_a m
  have h1 : HEq (a.map α) (C.id (a.obj m)) := hα.2
  have h2 : HEq (C.id (a.obj m)) (C.id (a.obj 0)) := by rw [hm]
  exact h1.trans h2

private theorem rMin_hom_const_app {C : SmallCat} {n : Nat} {x y : C.Obj}
    (f : RHom (minRelCat C) n ((constToRMin C).obj x) ((constToRMin C).obj y))
    {k : Nat} (σ : SimplexMap k n) :
    f.app σ = f.app (SimplexMap.id n) := by
  have h : C.comp (f.app σ) (C.id x) = C.comp (C.id y) (f.app (SimplexMap.id n)) :=
    f.nat (SimplexMap.id n) σ
  exact (C.comp_id _).symm.trans (h.trans (C.id_comp _))

private theorem rMin_hom_app_heq {C : SmallCat} {n : Nat} {a b : RObj (minRelCat C)}
    {x y : C.Obj} (ha : a = (constToRMin C).obj x) (hb : b = (constToRMin C).obj y)
    (f : RHom (minRelCat C) n a b) {k1 k2 : Nat} (σ1 : SimplexMap k1 n) (σ2 : SimplexMap k2 n) :
    HEq (f.app σ1) (f.app σ2) := by
  subst ha
  subst hb
  exact heq_of_eq ((rMin_hom_const_app f σ1).trans (rMin_hom_const_app f σ2).symm)

private theorem rMin_hom_app_eq {C : SmallCat} {n : Nat} {a b : RObj (minRelCat C)}
    (f : RHom (minRelCat C) n a b) (σ1 σ2 : SimplexMap 0 n) :
    f.app σ1 = f.app σ2 :=
  eq_of_heq (rMin_hom_app_heq (rObj_min_eq a) (rObj_min_eq b) f σ1 σ2)

private def rMinToConst (C : SmallCat) :
    SimpFunctor (rightAdjOfRel (minRelCat C)) (constSimpCat C) where
  obj := fun a => a.obj 0
  map := fun {n _ _} f => f.app (constZeroTo n)
  map_id := fun _ _ => rfl
  map_comp := fun _ _ => rfl
  map_reindex := fun {m n _ _} α f =>
    rMin_hom_app_eq f (SimplexMap.comp α (constZeroTo m)) (constZeroTo n)

private theorem rMin_iso_left_map {C : SmallCat} {n : Nat} {a b : RObj (minRelCat C)}
    {x y : C.Obj} (ha : a = (constToRMin C).obj x) (hb : b = (constToRMin C).obj y)
    (f : RHom (minRelCat C) n a b) :
    HEq ((SimpFunctor.comp (constToRMin C) (rMinToConst C)).map f) f := by
  subst ha
  subst hb
  apply heq_of_eq
  apply rHom_ext
  intro k σ
  exact (rMin_hom_const_app f (constZeroTo n)).trans (rMin_hom_const_app f σ).symm

private def rMinIsoConst (C : SmallCat) :
    SimpIso (rightAdjOfRel (minRelCat C)) (constSimpCat C) where
  toFun := rMinToConst C
  invFun := constToRMin C
  left_inv := by
    have hobj : (SimpFunctor.comp (constToRMin C) (rMinToConst C)).obj =
                (SimpFunctor.id (rightAdjOfRel (minRelCat C))).obj := by
      funext a
      exact (rObj_min_eq a).symm
    apply simpFunctor_ext hobj
    intro n a b f
    exact rMin_iso_left_map (rObj_min_eq a) (rObj_min_eq b) f
  right_inv := by
    apply simpFunctor_ext rfl
    intro n x y f; rfl

private theorem rMinIsoConst_nat {C D : SmallCat} (F : CatFunctor C D) :
    SimpFunctor.comp (rMinIsoConst D).toFun (rightAdjMap (minRelFunctor F)) =
      SimpFunctor.comp (constSimpFunctor F) (rMinIsoConst C).toFun := by
  apply simpFunctor_ext rfl
  intro n a b f; rfl

private def relConstPi (C : SmallCat) :
    RelFunctor (relCatOfSimp (constSimpCat C)) (minRelCat C) where
  toFunctor :=
    { obj := fun a => a.2
      map := fun af => af.2
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map_W := fun {_ _ _} hf => by
    cases hf with
    | cart _ _ x _ => exact IsIdHom.refl x

private def relConstIncl (C : SmallCat) :
    RelFunctor (minRelCat C) (relCatOfSimp (constSimpCat C)) where
  toFunctor :=
    { obj := fun x => (0, x)
      map := fun f => (SimplexMap.id 0, f)
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map_W := fun {x _ _} hf => by
    cases hf with
    | refl => exact RelW.cart (X := constSimpCat C) 0 0 x (SimplexMap.id 0)

private theorem relConst_retract (C : SmallCat) :
    ∃ (π : RelFunctor (relCatOfSimp (constSimpCat C)) (minRelCat C))
      (i : RelFunctor (minRelCat C) (relCatOfSimp (constSimpCat C))),
      RelFunctor.comp π i = RelFunctor.id (minRelCat C) ∧
      Nonempty (RelNatTransW (RelFunctor.comp i π)
        (RelFunctor.id (relCatOfSimp (constSimpCat C)))) := by
  refine ⟨relConstPi C, relConstIncl C, ?_, ?_⟩
  · apply relFunctor_ext
    apply catFunctor_ext rfl
    intro x y f; rfl
  · refine ⟨{
      app := fun a => (toZero a.1, C.id a.2)
      app_W := fun a => RelW.cart 0 a.1 a.2 (toZero a.1)
      naturality := fun {a b} af => by
        cases a with
        | mk m x =>
          cases b with
          | mk n y =>
            cases af with
            | mk α f =>
              apply Prod.ext
              · apply simplexMap_ext
                intro i
                exact Fin.ext rfl
              · exact (C.id_comp f).trans (C.comp_id f).symm }⟩

/-! ### Part 4: Strong DK-equivalence and non-isomorphism of `perturbSimpCat` -/

private theorem minOne_constZero {n : Nat} (s : SimplexMap n 1) :
    SimplexMap.minOne s (SimplexMap.constZero n) = SimplexMap.constZero n := by
  apply simplexMap_ext
  intro i
  show (if (s.toFun i).val ≤ 0 then s.toFun i else ⟨0, Nat.zero_lt_succ 1⟩) = ⟨0, Nat.zero_lt_succ 1⟩
  by_cases h : (s.toFun i).val ≤ 0
  · simp only [h, ↓reduceIte]
    exact Fin.ext (Nat.eq_zero_of_le_zero h)
  · simp only [h, ↓reduceIte]

private theorem minOne_constOne {n : Nat} (s : SimplexMap n 1) :
    SimplexMap.minOne s (SimplexMap.constOne n) = s := by
  apply simplexMap_ext
  intro i
  show (if (s.toFun i).val ≤ 1 then s.toFun i else ⟨1, Nat.lt_succ_self 1⟩) = s.toFun i
  have h : (s.toFun i).val ≤ 1 := Nat.lt_succ_iff.mp (s.toFun i).isLt
  simp only [h, ↓reduceIte]

private theorem minOne_comp {m n : Nat} (s t : SimplexMap n 1) (α : SimplexMap m n) :
    SimplexMap.minOne (SimplexMap.comp s α) (SimplexMap.comp t α) =
      SimplexMap.comp (SimplexMap.minOne s t) α := by
  apply simplexMap_ext
  intro i
  rfl

private def perturbProjStrongDK (X : SimpCat) : StrongDKEquiv (perturbProj X) where
  obj_inv := fun x => x
  obj_left_inv := fun _ => rfl
  obj_right_inv := fun _ => rfl
  hom_equiv := fun x y =>
    let toF : SimpSetMap (homSimpSet (perturbSimpCat X) x y) (homSimpSet X x y) :=
      homSimpSetMap (perturbProj X) x y
    let invF : SimpSetMap (homSimpSet X x y) (homSimpSet (perturbSimpCat X) x y) :=
      { app := fun n f => (f, SimplexMap.constZero n)
        nat := fun _ _ => rfl }
    ⟨{ toFun := toF
       invFun := invF
       left_homotopy :=
         { homotopy := fun _ fs t => (fs.1, SimplexMap.minOne fs.2 t)
           nat := fun α fs t => by
             apply Prod.ext
             · rfl
             · exact minOne_comp fs.2 t α
           at_zero := fun _ fs => by
             apply Prod.ext
             · rfl
             · exact minOne_constZero fs.2
           at_one := fun _ fs => by
             cases fs with
             | mk f s =>
               apply Prod.ext
               · rfl
               · exact minOne_constOne s }
       right_homotopy :=
         { homotopy := fun _ f _ => f
           nat := fun _ _ _ => rfl
           at_zero := fun _ _ => rfl
           at_one := fun _ _ => rfl } }, rfl⟩

private theorem perturbProj_nat {X Y : SimpCat} (F : SimpFunctor X Y) :
    SimpFunctor.comp (perturbProj Y) (perturbSimpFunctor F) =
      SimpFunctor.comp F (perturbProj X) := by
  apply simpFunctor_ext rfl
  intro n x y f; rfl

private theorem perturb_terminal_not_iso :
    ¬ Nonempty (SimpIso (perturbSimpCat (constSimpCat terminalCat))
                        (constSimpCat terminalCat)) := by
  intro ⟨iso⟩
  let u : (perturbSimpCat (constSimpCat terminalCat)).Hom 0 PUnit.unit PUnit.unit :=
    (PUnit.unit, SimplexMap.constZero 0)
  let v : (perturbSimpCat (constSimpCat terminalCat)).Hom 0 PUnit.unit PUnit.unit :=
    (PUnit.unit, SimplexMap.constOne 0)
  have hmap : iso.toFun.map u = iso.toFun.map v := rfl
  have hinv : iso.invFun.map (iso.toFun.map u) = iso.invFun.map (iso.toFun.map v) :=
    congrArg iso.invFun.map hmap
  have hcomp : ∀ (w : (perturbSimpCat (constSimpCat terminalCat)).Hom 0 PUnit.unit PUnit.unit),
      iso.invFun.map (iso.toFun.map w) = w := by
    intro w
    have h1 := iso.left_inv
    have h2 : (SimpFunctor.comp iso.invFun iso.toFun).map w = w := by
      rw [h1]; rfl
    exact h2
  have huv : u = v := (hcomp u).symm.trans (hinv.trans (hcomp v))
  have h01 : SimplexMap.constZero 0 = SimplexMap.constOne 0 := congrArg Prod.snd huv
  have hval : ((SimplexMap.constZero 0).toFun ⟨0, Nat.zero_lt_one⟩).val =
              ((SimplexMap.constOne 0).toFun ⟨0, Nat.zero_lt_one⟩).val :=
    congrArg (fun α => (α.toFun ⟨0, Nat.zero_lt_one⟩).val) h01
  exact Nat.zero_ne_one hval

private def simpIso_comp {X Y Z : SimpCat} (e2 : SimpIso Y Z) (e1 : SimpIso X Y) :
    SimpIso X Z where
  toFun := SimpFunctor.comp e2.toFun e1.toFun
  invFun := SimpFunctor.comp e1.invFun e2.invFun
  left_inv := by
    rw [simpFunctor_comp_assoc, ← simpFunctor_comp_assoc e2.invFun, e2.left_inv,
        simpFunctor_id_comp, e1.left_inv]
  right_inv := by
    rw [simpFunctor_comp_assoc, ← simpFunctor_comp_assoc e1.toFun, e1.right_inv,
        simpFunctor_id_comp, e2.right_inv]

private def simpIso_symm {X Y : SimpCat} (e : SimpIso X Y) : SimpIso Y X where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

private def perturbSimpIso {X Y : SimpCat} (e : SimpIso X Y) :
    SimpIso (perturbSimpCat X) (perturbSimpCat Y) where
  toFun := perturbSimpFunctor e.toFun
  invFun := perturbSimpFunctor e.invFun
  left_inv := by
    have h1 : ∀ {U V W : SimpCat} (G : SimpFunctor V W) (F : SimpFunctor U V),
        SimpFunctor.comp (perturbSimpFunctor G) (perturbSimpFunctor F) =
          perturbSimpFunctor (SimpFunctor.comp G F) := fun _ _ => by
      apply simpFunctor_ext rfl; intro n x y f; rfl
    rw [h1, e.left_inv]
    apply simpFunctor_ext rfl
    intro n x y f; cases f; rfl
  right_inv := by
    have h1 : ∀ {U V W : SimpCat} (G : SimpFunctor V W) (F : SimpFunctor U V),
        SimpFunctor.comp (perturbSimpFunctor G) (perturbSimpFunctor F) =
          perturbSimpFunctor (SimpFunctor.comp G F) := fun _ _ => by
      apply simpFunctor_ext rfl; intro n x y f; rfl
    rw [h1, e.right_inv]
    apply simpFunctor_ext rfl
    intro n x y f; cases f; rfl

end W3_mo_256639

theorem OMA.solution : type_of% @OMA.S_mo_256639.main := by
  refine ⟨⟨W3_mo_256639.relMapOfSimp_id, fun G F => W3_mo_256639.relMapOfSimp_comp G F⟩,
          ⟨⟨W3_mo_256639.relLeftAdjoint, rfl, fun F => HEq.rfl⟩,
           W3_mo_256639.leftAdjoint_unique⟩,
          ⟨⟨W3_mo_256639.rMinIsoConst, fun F => W3_mo_256639.rMinIsoConst_nat F⟩,
           W3_mo_256639.relConst_retract⟩,
          ⟨fun X => ⟨W3_mo_256639.perturbProjStrongDK X⟩,
           fun F => W3_mo_256639.perturbProj_nat F,
           W3_mo_256639.perturb_terminal_not_iso, ?_⟩⟩
  intro L ⟨e⟩
  refine ⟨fun A => ⟨W3_mo_256639.perturbProjStrongDK (L A)⟩, ?_⟩
  intro ⟨iso⟩
  exact W3_mo_256639.perturb_terminal_not_iso
    ⟨W3_mo_256639.simpIso_comp e (W3_mo_256639.simpIso_comp iso
      (W3_mo_256639.perturbSimpIso (W3_mo_256639.simpIso_symm e)))⟩
