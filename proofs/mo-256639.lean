import OMAStatements.S_mo_256639

open OMA.S_mo_256639

namespace OMA.P_mo_256639

/-! ## Generic extensionality lemmas -/

theorem smap_ext {m n : Nat} {f g : SimplexMap m n} (h : ∀ i, f.toFun i = g.toFun i) : f = g := by
  obtain ⟨f1, f2⟩ := f
  obtain ⟨g1, g2⟩ := g
  have : f1 = g1 := funext h
  subst this
  rfl

theorem sf_ext {X Y : SimpCat} {F G : SimpFunctor X Y} (ho : ∀ x, F.obj x = G.obj x)
    (hm : ∀ n x y (f : X.Hom n x y), HEq (F.map f) (G.map f)) : F = G := by
  obtain ⟨o1, m1, a1, b1, c1⟩ := F
  obtain ⟨o2, m2, a2, b2, c2⟩ := G
  have h : o1 = o2 := funext ho
  subst h
  have h2 : @m1 = @m2 := by
    funext n x y f
    exact eq_of_heq (hm n x y f)
  subst h2
  rfl

theorem rf_ext {A B : RelCat} {F G : RelFunctor A B} (ho : ∀ x, F.toFunctor.obj x = G.toFunctor.obj x)
    (hm : ∀ x y (f : A.cat.Hom x y), HEq (F.toFunctor.map f) (G.toFunctor.map f)) : F = G := by
  obtain ⟨⟨o1, m1, i1, c1⟩, w1⟩ := F
  obtain ⟨⟨o2, m2, i2, c2⟩, w2⟩ := G
  have h : o1 = o2 := funext ho
  subst h
  have h2 : @m1 = @m2 := by
    funext x y f
    exact eq_of_heq (hm x y f)
  subst h2
  rfl

theorem robj_ext {A : RelCat} {a b : RObj A} (ho : ∀ n, a.obj n = b.obj n)
    (hm : ∀ m n (α : SimplexMap n m), HEq (a.map α) (b.map α)) : a = b := by
  obtain ⟨o1, m1, w1, i1, c1⟩ := a
  obtain ⟨o2, m2, w2, i2, c2⟩ := b
  have h : o1 = o2 := funext ho
  subst h
  have h2 : @m1 = @m2 := by
    funext m n α
    exact eq_of_heq (hm m n α)
  subst h2
  rfl

theorem rhom_ext {A : RelCat} {n : Nat} {a b : RObj A} {u v : RHom A n a b}
    (h : ∀ {k} (σ : SimplexMap k n), u.app σ = v.app σ) : u = v := by
  obtain ⟨u1, u2⟩ := u
  obtain ⟨v1, v2⟩ := v
  have h2 : @u1 = @v1 := by
    funext k σ
    exact h σ
  subst h2
  rfl

theorem rhom_hext {A : RelCat} {n : Nat} {a a' b b' : RObj A} (ha : a = a') (hb : b = b')
    (u : RHom A n a b) (v : RHom A n a' b')
    (h : ∀ k (σ : SimplexMap k n), HEq (u.app σ) (v.app σ)) : HEq u v := by
  subst ha
  subst hb
  obtain ⟨u1, u2⟩ := u
  obtain ⟨v1, v2⟩ := v
  have h2 : @u1 = @v1 := by
    funext k σ
    exact eq_of_heq (h k σ)
  subst h2
  rfl

theorem comp_id_rel {A B : RelCat} (F : RelFunctor A B) :
    RelFunctor.comp F (RelFunctor.id A) = F := rfl

theorem id_comp_rel {A B : RelCat} (F : RelFunctor A B) :
    RelFunctor.comp (RelFunctor.id B) F = F := rfl

/-! ## The adjunction Rel ⊣ R -/

def relHomMk {X : SimpCat} {m n : Nat} {x y : X.Obj} (α : SimplexMap n m) (f : X.Hom n x y) :
    (relCatOfSimp X).cat.Hom (m, x) (n, y) := (α, f)

theorem rel_cart_comp {X : SimpCat} {k m n : Nat} (α : SimplexMap n m) (β : SimplexMap k n)
    (x : X.Obj) :
    relHomMk (SimplexMap.comp α β) (X.id k x) =
      (relCatOfSimp X).cat.comp (relHomMk β (X.id k x)) (relHomMk α (X.id n x)) := by
  show (SimplexMap.comp α β, X.id k x) =
    (SimplexMap.comp α β, X.comp (X.id k x) (X.reindex β (X.id n x)))
  rw [X.reindex_map_id, X.id_comp]

def toRObj {X : SimpCat} {A : RelCat} (F : RelFunctor (relCatOfSimp X) A) (x : X.Obj) :
    RObj A where
  obj n := F.toFunctor.obj (n, x)
  map {m n} α := F.toFunctor.map (relHomMk α (X.id n x))
  map_W {m n} α := F.map_W (RelW.cart m n x α)
  map_id n := F.toFunctor.map_id (n, x)
  map_comp α β :=
    (congrArg (fun h => F.toFunctor.map h) (rel_cart_comp α β x)).trans
      (F.toFunctor.map_comp _ _)

theorem toR_nat {X : SimpCat} {A : RelCat} (F : RelFunctor (relCatOfSimp X) A) {n : Nat}
    {x y : X.Obj} (f : X.Hom n x y) {j k : Nat} (σ : SimplexMap k n) (β : SimplexMap j k) :
    A.cat.comp (F.toFunctor.map (relHomMk (SimplexMap.id j) (X.reindex (SimplexMap.comp σ β) f)))
        (F.toFunctor.map (relHomMk β (X.id j x))) =
      A.cat.comp (F.toFunctor.map (relHomMk β (X.id j y)))
        (F.toFunctor.map (relHomMk (SimplexMap.id k) (X.reindex σ f))) := by
  refine (F.toFunctor.map_comp _ _).symm.trans
    (Eq.trans (congrArg (fun h => F.toFunctor.map h) ?_) (F.toFunctor.map_comp _ _))
  show (SimplexMap.comp β (SimplexMap.id j),
      X.comp (X.reindex (SimplexMap.comp σ β) f) (X.reindex (SimplexMap.id j) (X.id j x))) =
    (SimplexMap.comp (SimplexMap.id k) β, X.comp (X.id j y) (X.reindex β (X.reindex σ f)))
  rw [X.reindex_id, X.comp_id, X.id_comp, X.reindex_comp] <;> rfl

def toR {X : SimpCat} {A : RelCat} (F : RelFunctor (relCatOfSimp X) A) :
    SimpFunctor X (rightAdjOfRel A) where
  obj x := toRObj F x
  map {n x y} f :=
    { app := fun {k} σ => F.toFunctor.map (relHomMk (SimplexMap.id k) (X.reindex σ f))
      nat := fun σ β => toR_nat F f σ β }
  map_id n x := rhom_ext (fun σ => by
    show F.toFunctor.map (relHomMk (SimplexMap.id _) (X.reindex σ (X.id n x))) = A.cat.id _
    rw [X.reindex_map_id]
    exact F.toFunctor.map_id _)
  map_comp g f := rhom_ext (fun σ => by
    show F.toFunctor.map (relHomMk (SimplexMap.id _) (X.reindex σ (X.comp g f))) =
      A.cat.comp (F.toFunctor.map (relHomMk (SimplexMap.id _) (X.reindex σ g)))
        (F.toFunctor.map (relHomMk (SimplexMap.id _) (X.reindex σ f)))
    refine Eq.trans (congrArg (fun h => F.toFunctor.map h) ?_) (F.toFunctor.map_comp _ _)
    rw [X.reindex_map_comp]
    show (SimplexMap.id _, X.comp (X.reindex σ g) (X.reindex σ f)) =
      (SimplexMap.comp (SimplexMap.id _) (SimplexMap.id _),
        X.comp (X.reindex σ g) (X.reindex (SimplexMap.id _) (X.reindex σ f)))
    rw [X.reindex_id] <;> rfl)
  map_reindex α f := rhom_ext (fun ρ => by
    show F.toFunctor.map (relHomMk (SimplexMap.id _) (X.reindex ρ (X.reindex α f))) =
      F.toFunctor.map (relHomMk (SimplexMap.id _) (X.reindex (SimplexMap.comp α ρ) f))
    rw [X.reindex_comp])

def toL {X : SimpCat} {A : RelCat} (G : SimpFunctor X (rightAdjOfRel A)) :
    RelFunctor (relCatOfSimp X) A where
  toFunctor :=
    { obj := fun p => (G.obj p.2).obj p.1
      map := fun {p q} h => A.cat.comp ((G.map h.2).app (SimplexMap.id q.1)) ((G.obj p.2).map h.1)
      map_id := fun p => by
        show A.cat.comp ((G.map (X.id p.1 p.2)).app (SimplexMap.id p.1))
            ((G.obj p.2).map (SimplexMap.id p.1)) = A.cat.id _
        rw [G.map_id, (G.obj p.2).map_id]
        exact A.cat.comp_id _
      map_comp := fun {p q r} g h => by
        show A.cat.comp ((G.map (X.comp g.2 (X.reindex g.1 h.2))).app (SimplexMap.id r.1))
            ((G.obj p.2).map (SimplexMap.comp h.1 g.1)) =
          A.cat.comp (A.cat.comp ((G.map g.2).app (SimplexMap.id r.1)) ((G.obj q.2).map g.1))
            (A.cat.comp ((G.map h.2).app (SimplexMap.id q.1)) ((G.obj p.2).map h.1))
        rw [G.map_comp, G.map_reindex, (G.obj p.2).map_comp]
        show A.cat.comp (A.cat.comp ((G.map g.2).app (SimplexMap.id r.1)) ((G.map h.2).app g.1))
            (A.cat.comp ((G.obj p.2).map g.1) ((G.obj p.2).map h.1)) = _
        have hn : A.cat.comp ((G.map h.2).app g.1) ((G.obj p.2).map g.1) =
            A.cat.comp ((G.obj q.2).map g.1) ((G.map h.2).app (SimplexMap.id q.1)) :=
          (G.map h.2).nat (SimplexMap.id _) g.1
        rw [A.cat.assoc, ← A.cat.assoc ((G.map h.2).app g.1), hn]
        simp only [A.cat.assoc] }
  map_W := fun {p q h} hw => by
    cases hw with
    | cart m n x α =>
      show A.W (A.cat.comp ((G.map (X.id n x)).app (SimplexMap.id n)) ((G.obj x).map α))
      rw [G.map_id]
      exact A.W_comp (A.W_id _) ((G.obj x).map_W α)

theorem toL_toR {X : SimpCat} {A : RelCat} (F : RelFunctor (relCatOfSimp X) A) :
    toL (toR F) = F :=
  rf_ext (fun _ => rfl) (fun p q h => heq_of_eq (by
    obtain ⟨α, f⟩ := h
    show A.cat.comp (F.toFunctor.map (relHomMk (SimplexMap.id _) (X.reindex (SimplexMap.id _) f)))
        (F.toFunctor.map (relHomMk α (X.id _ p.2))) = _
    refine Eq.trans (F.toFunctor.map_comp _ _).symm (congrArg (fun h => F.toFunctor.map h) ?_)
    show (SimplexMap.comp α (SimplexMap.id _),
        X.comp (X.reindex (SimplexMap.id _) f) (X.reindex (SimplexMap.id _) (X.id _ p.2))) = (α, f)
    rw [X.reindex_id, X.reindex_id, X.comp_id] <;> rfl))

theorem toR_toL_obj {X : SimpCat} {A : RelCat} (G : SimpFunctor X (rightAdjOfRel A)) (x : X.Obj) :
    (toR (toL G)).obj x = G.obj x :=
  robj_ext (fun _ => rfl) (fun m n α => heq_of_eq (by
    show A.cat.comp ((G.map (X.id n x)).app (SimplexMap.id n)) ((G.obj x).map α) = (G.obj x).map α
    rw [G.map_id]
    exact A.cat.id_comp _))

theorem toR_toL {X : SimpCat} {A : RelCat} (G : SimpFunctor X (rightAdjOfRel A)) :
    toR (toL G) = G :=
  sf_ext (fun x => toR_toL_obj G x) (fun n x y f =>
    rhom_hext (toR_toL_obj G x) (toR_toL_obj G y) _ _ (fun k σ => heq_of_eq (by
      show A.cat.comp ((G.map (X.reindex σ f)).app (SimplexMap.id k))
          ((G.obj x).map (SimplexMap.id k)) = (G.map f).app σ
      rw [G.map_reindex, (G.obj x).map_id]
      exact A.cat.comp_id _)))

theorem toR_nat_left {X Y : SimpCat} {A : RelCat} (H : SimpFunctor X Y)
    (F : RelFunctor (relCatOfSimp Y) A) :
    toR (RelFunctor.comp F (relMapOfSimp H)) = SimpFunctor.comp (toR F) H := by
  have ho : ∀ x, (toR (RelFunctor.comp F (relMapOfSimp H))).obj x = (toR F).obj (H.obj x) :=
    fun x => robj_ext (fun _ => rfl) (fun m n α => heq_of_eq (by
      show F.toFunctor.map (relHomMk α (H.map (X.id n x))) =
        F.toFunctor.map (relHomMk α (Y.id n (H.obj x)))
      rw [H.map_id]))
  exact sf_ext ho (fun n x y f => rhom_hext (ho x) (ho y) _ _ (fun k σ => heq_of_eq (by
    show F.toFunctor.map (relHomMk (SimplexMap.id k) (H.map (X.reindex σ f))) =
      F.toFunctor.map (relHomMk (SimplexMap.id k) (Y.reindex σ (H.map f)))
    rw [H.map_reindex])))

theorem toR_nat_right {X : SimpCat} {A B : RelCat} (F : RelFunctor (relCatOfSimp X) A)
    (K : RelFunctor A B) :
    toR (RelFunctor.comp K F) = SimpFunctor.comp (rightAdjMap K) (toR F) := rfl

theorem rel_map_id (X : SimpCat) :
    relMapOfSimp (SimpFunctor.id X) = RelFunctor.id (relCatOfSimp X) := rfl

theorem rel_map_comp {X Y Z : SimpCat} (G : SimpFunctor Y Z) (F : SimpFunctor X Y) :
    relMapOfSimp (SimpFunctor.comp G F) = RelFunctor.comp (relMapOfSimp G) (relMapOfSimp F) := rfl

def adj : LeftAdjointToR where
  obj := relCatOfSimp
  map := relMapOfSimp
  map_id := rel_map_id
  map_comp := rel_map_comp
  toRight := toR
  toLeft := toL
  left_inv := toL_toR
  right_inv := toR_toL
  nat_left := toR_nat_left
  nat_right := toR_nat_right

theorem toR_inj {X : SimpCat} {A : RelCat} {a b : RelFunctor (relCatOfSimp X) A}
    (h : toR a = toR b) : a = b :=
  (toL_toR a).symm.trans ((congrArg toL h).trans (toL_toR b))

theorem Linj (L : LeftAdjointToR) {X : SimpCat} {A : RelCat} {a b : RelFunctor (L.obj X) A}
    (h : L.toRight a = L.toRight b) : a = b :=
  (L.left_inv a).symm.trans ((congrArg L.toLeft h).trans (L.left_inv b))

def isoL (L : LeftAdjointToR) (X : SimpCat) : RelIso (L.obj X) (relCatOfSimp X) where
  toFun := L.toLeft (toR (RelFunctor.id (relCatOfSimp X)))
  invFun := toL (L.toRight (RelFunctor.id (L.obj X)))
  left_inv := Linj L (by
    rw [L.nat_right, L.right_inv, ← toR_nat_right, comp_id_rel, toR_toL])
  right_inv := toR_inj (by
    rw [toR_nat_right, toR_toL, ← L.nat_right, comp_id_rel, L.right_inv])

theorem isoL_nat (L : LeftAdjointToR) {X Y : SimpCat} (F : SimpFunctor X Y) :
    RelFunctor.comp (L.toLeft (toR (RelFunctor.id (relCatOfSimp Y)))) (L.map F) =
      RelFunctor.comp (relMapOfSimp F) (L.toLeft (toR (RelFunctor.id (relCatOfSimp X)))) :=
  Linj L (by
    rw [L.nat_left, L.right_inv, L.nat_right, L.right_inv, ← toR_nat_right, comp_id_rel,
      ← toR_nat_left, id_comp_rel])

/-! ## R(min C) and const C -/

def vtx (n : Nat) (v : Fin (n + 1)) : SimplexMap 0 n := ⟨fun _ => v, fun _ _ _ => Nat.le_refl _⟩

def toZ (n : Nat) : SimplexMap n 0 :=
  ⟨fun _ => ⟨0, Nat.zero_lt_succ 0⟩, fun _ _ _ => Nat.le_refl _⟩

theorem isId_eq {C : SmallCat} {x y : C.Obj} {f : C.Hom x y} (h : IsIdHom C f) : x = y := by
  cases h; rfl

theorem isId_heq {C : SmallCat} {x y : C.Obj} {f : C.Hom x y} (h : IsIdHom C f) :
    HEq f (C.id x) := by
  cases h; rfl

theorem id_heq {C : SmallCat} {x y : C.Obj} (h : x = y) : HEq (C.id x) (C.id y) := by
  subst h; rfl

theorem heq_core (C : SmallCat) {x x' y y' : C.Obj} (p : C.Hom x y) (q : C.Hom x' y')
    (mx : C.Hom x x') (my : C.Hom y y') (hx : IsIdHom C mx) (hy : IsIdHom C my)
    (h : C.comp q mx = C.comp my p) : HEq p q := by
  cases hx
  cases hy
  rw [C.comp_id, C.id_comp] at h
  subst h
  exact HEq.rfl

theorem app_heq {C : SmallCat} {n : Nat} {a b : RObj (minRelCat C)} (f : RHom (minRelCat C) n a b)
    {j k : Nat} (σ : SimplexMap k n) (β : SimplexMap j k) :
    HEq (f.app σ) (f.app (SimplexMap.comp σ β)) :=
  heq_core C (f.app σ) (f.app (SimplexMap.comp σ β)) (a.map β) (b.map β) (a.map_W β) (b.map_W β)
    (f.nat σ β)

def bridge (n : Nat) (σ : SimplexMap 0 n) : SimplexMap 1 n where
  toFun := fun i => if i.val = 0 then ⟨0, Nat.zero_lt_succ n⟩ else σ.toFun ⟨0, Nat.zero_lt_succ 0⟩
  mono := fun i j h => by
    by_cases hi : i.val = 0
    · simp [hi]
    · have hj : ¬ j.val = 0 := by omega
      simp [hi, hj]

theorem bridge_e0 (n : Nat) (σ : SimplexMap 0 n) :
    SimplexMap.comp (bridge n σ) (vtx 1 ⟨0, by omega⟩) = vtx n ⟨0, Nat.zero_lt_succ n⟩ :=
  smap_ext (fun _ => rfl)

theorem bridge_e1 (n : Nat) (σ : SimplexMap 0 n) :
    SimplexMap.comp (bridge n σ) (vtx 1 ⟨1, by omega⟩) = σ := by
  apply smap_ext
  intro i
  have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by have := i.isLt; show i.val = 0; omega)
  subst hi
  rfl

theorem app_indep {C : SmallCat} {n : Nat} {a b : RObj (minRelCat C)}
    (f : RHom (minRelCat C) n a b) (σ : SimplexMap 0 n) :
    f.app σ = f.app (vtx n ⟨0, Nat.zero_lt_succ n⟩) := by
  have h0 := app_heq f (bridge n σ) (vtx 1 ⟨0, by omega⟩)
  have h1 := app_heq f (bridge n σ) (vtx 1 ⟨1, by omega⟩)
  rw [bridge_e0] at h0
  rw [bridge_e1] at h1
  exact eq_of_heq (h1.symm.trans h0)

theorem app_to_vtx {C : SmallCat} {n : Nat} {a b : RObj (minRelCat C)}
    (f : RHom (minRelCat C) n a b) {k : Nat} (σ : SimplexMap k n) :
    HEq (f.app σ) (f.app (vtx n ⟨0, Nat.zero_lt_succ n⟩)) :=
  (app_heq f σ (vtx k ⟨0, Nat.zero_lt_succ k⟩)).trans (heq_of_eq (app_indep f _))

def minToConst (C : SmallCat) : SimpFunctor (rightAdjOfRel (minRelCat C)) (constSimpCat C) where
  obj a := a.obj 0
  map {n _ _} f := f.app (vtx n ⟨0, Nat.zero_lt_succ n⟩)
  map_id _ _ := rfl
  map_comp _ _ := rfl
  map_reindex α f := app_indep f _

def constRObj (C : SmallCat) (c : C.Obj) : RObj (minRelCat C) where
  obj _ := c
  map _ := C.id c
  map_W _ := IsIdHom.refl c
  map_id _ := rfl
  map_comp _ _ := (C.id_comp _).symm

def constToMin (C : SmallCat) : SimpFunctor (constSimpCat C) (rightAdjOfRel (minRelCat C)) where
  obj c := constRObj C c
  map {n c d} g :=
    { app := fun _ => g
      nat := fun _ _ => (C.comp_id g).trans (C.id_comp g).symm }
  map_id _ _ := rfl
  map_comp _ _ := rfl
  map_reindex _ _ := rfl

theorem robj_min_eq {C : SmallCat} (a : RObj (minRelCat C)) : constRObj C (a.obj 0) = a :=
  robj_ext (fun n => isId_eq (C := C) (a.map_W (toZ n)))
    (fun m _ α => (id_heq (isId_eq (C := C) (a.map_W (toZ m)))).trans
      (isId_heq (C := C) (a.map_W α)).symm)

def isoMin (C : SmallCat) : SimpIso (rightAdjOfRel (minRelCat C)) (constSimpCat C) where
  toFun := minToConst C
  invFun := constToMin C
  left_inv := sf_ext (fun a => robj_min_eq a) (fun _ a b f =>
    rhom_hext (robj_min_eq a) (robj_min_eq b) _ _ (fun _ σ => (app_to_vtx f σ).symm))
  right_inv := rfl

/-! ## Rel(const C) retracts onto min C -/

def piC (C : SmallCat) : RelFunctor (relCatOfSimp (constSimpCat C)) (minRelCat C) where
  toFunctor :=
    { obj := fun p => p.2
      map := fun h => h.2
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map_W := fun hw => by
    cases hw with
    | cart m n x α => exact IsIdHom.refl x

def iC (C : SmallCat) : RelFunctor (minRelCat C) (relCatOfSimp (constSimpCat C)) where
  toFunctor :=
    { obj := fun c => (0, c)
      map := fun {x y} f => ((SimplexMap.id 0, f) : SimplexMap 0 0 × C.Hom x y)
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map_W := fun hw => by
    cases hw with
    | refl => exact RelW.cart 0 0 _ (SimplexMap.id 0)

def natC (C : SmallCat) :
    RelNatTransW (RelFunctor.comp (iC C) (piC C)) (RelFunctor.id (relCatOfSimp (constSimpCat C))) where
  app := fun p => ((toZ p.1, C.id p.2) : SimplexMap p.1 0 × C.Hom p.2 p.2)
  app_W := fun p => RelW.cart 0 p.1 p.2 (toZ p.1)
  naturality := fun {p q} h =>
    Prod.ext (smap_ext (fun _ => rfl)) ((C.id_comp _).trans (C.comp_id _).symm)

/-! ## Perturbation -/

theorem minOne_zero {n : Nat} (s : SimplexMap n 1) :
    SimplexMap.minOne s (SimplexMap.constZero n) = SimplexMap.constZero n := by
  apply smap_ext
  intro i
  show (if (s.toFun i).val ≤ 0 then s.toFun i else ⟨0, Nat.zero_lt_succ 1⟩) = ⟨0, Nat.zero_lt_succ 1⟩
  by_cases h : (s.toFun i).val ≤ 0
  · rw [if_pos h]; exact Fin.ext (Nat.le_zero.mp h)
  · rw [if_neg h]

theorem minOne_one {n : Nat} (s : SimplexMap n 1) :
    SimplexMap.minOne s (SimplexMap.constOne n) = s := by
  apply smap_ext
  intro i
  show (if (s.toFun i).val ≤ 1 then s.toFun i else ⟨1, Nat.lt_succ_self 1⟩) = s.toFun i
  rw [if_pos (Nat.lt_succ_iff.mp (s.toFun i).isLt)]

def dk (X : SimpCat) : StrongDKEquiv (perturbProj X) where
  obj_inv := fun x => x
  obj_left_inv := fun _ => rfl
  obj_right_inv := fun _ => rfl
  hom_equiv := fun x y =>
    ⟨{ toFun := homSimpSetMap (perturbProj X) x y
       invFun :=
        { app := fun n f => ((f, SimplexMap.constZero n) : X.Hom n x y × SimplexMap n 1)
          nat := fun _ _ => rfl }
       left_homotopy :=
        { homotopy := fun n p t => ((p.1, SimplexMap.minOne p.2 t) : X.Hom n x y × SimplexMap n 1)
          nat := fun _ _ _ => rfl
          at_zero := fun _ p => Prod.ext rfl (minOne_zero p.2)
          at_one := fun _ p => Prod.ext rfl (minOne_one p.2) }
       right_homotopy :=
        { homotopy := fun _ f _ => f
          nat := fun _ _ _ => rfl
          at_zero := fun _ _ => rfl
          at_one := fun _ _ => rfl } }, rfl⟩

def HomSub (X : SimpCat) : Prop := ∀ (x y : X.Obj) (f g : X.Hom 0 x y), f = g

theorem map_heq_of_eq_id {X : SimpCat} (F : SimpFunctor X X) (h : F = SimpFunctor.id X)
    {n : Nat} {x y : X.Obj} (f : X.Hom n x y) : HEq (F.map f) f := by
  subst h; rfl

theorem homSub_of_iso {X Y : SimpCat} (e : SimpIso X Y) (hY : HomSub Y) : HomSub X := by
  intro x y f g
  have h1 := map_heq_of_eq_id _ e.left_inv f
  have h2 := map_heq_of_eq_id _ e.left_inv g
  have h3 : e.toFun.map f = e.toFun.map g := hY _ _ _ _
  have h4 : (SimpFunctor.comp e.invFun e.toFun).map f =
      (SimpFunctor.comp e.invFun e.toFun).map g := congrArg e.invFun.map h3
  exact eq_of_heq (h1.symm.trans ((heq_of_eq h4).trans h2))

def SimpIso_symm {X Y : SimpCat} (e : SimpIso X Y) : SimpIso Y X :=
  ⟨e.invFun, e.toFun, e.right_inv, e.left_inv⟩

theorem const_sub : HomSub (constSimpCat terminalCat) := fun _ _ _ _ => rfl

theorem perturb_not (X : SimpCat) (x : X.Obj) : ¬ HomSub (perturbSimpCat X) := fun h => by
  have := congrArg (fun p : X.Hom 0 x x × SimplexMap 0 1 => (p.2.toFun ⟨0, Nat.zero_lt_succ 0⟩).val)
    (h x x ((X.id 0 x, SimplexMap.constOne 0) : X.Hom 0 x x × SimplexMap 0 1)
      ((X.id 0 x, SimplexMap.constZero 0) : X.Hom 0 x x × SimplexMap 0 1))
  have h10 : (1 : Nat) = 0 := this
  exact absurd h10 (by decide)

end OMA.P_mo_256639

open OMA.P_mo_256639
theorem OMA.solution : type_of% @OMA.S_mo_256639.main := by
  refine ⟨⟨rel_map_id, fun G F => rel_map_comp G F⟩, ⟨⟨adj, rfl, fun _ => HEq.rfl⟩,
    fun L => ⟨isoL L, fun F => isoL_nat L F⟩⟩,
    ⟨⟨isoMin, fun _ => rfl⟩, fun C => ⟨piC C, iC C, rfl, ⟨natC C⟩⟩⟩,
    ⟨fun X => ⟨dk X⟩, fun _ => rfl, ?_, ?_⟩⟩
  · rintro ⟨e⟩
    exact perturb_not _ () (homSub_of_iso e const_sub)
  · intro L ⟨e⟩
    refine ⟨fun A => ⟨dk _⟩, ?_⟩
    rintro ⟨e2⟩
    exact perturb_not _ (e.invFun.obj ()) (homSub_of_iso e2 (homSub_of_iso e const_sub))
