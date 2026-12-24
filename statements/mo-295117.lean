import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_295117

/-! # MathOverflow 295117: Coend Formula for Derived Enriched Left Kan Extension

Formalization of the classical coend formula for left Kan extensions, the two-sided
simplicial bar construction (homotopy coend) giving the derived left Kan extension
`L f_! X(d) = B_•(D(f(-), d), C, X)`, its simplicial identities, `π_0` recovery of
the ordinary coend, extra-degeneracy resolution of representables, levelwise
homotopy invariance, and an explicit chain-complex witness on the walking span
demonstrating why the naive coend fails to preserve pointwise quasi-isomorphisms
while the homotopy coend succeeds.
-/

/-! ## Section 1: Small Categories, Functors, Coends, and Left Kan Extensions -/

/-- A small category with explicit identity and associativity laws. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- A covariant functor between small categories. -/
structure CatFunctor (C D : SmallCat) where
  obj : C.Obj → D.Obj
  map : {X Y : C.Obj} → C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- Composition of covariant functors. -/
def compFunctor {C D E : SmallCat} (G : CatFunctor D E) (F : CatFunctor C D) :
    CatFunctor C E where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)
  map_id X := by rw [F.map_id, G.map_id]
  map_comp g f := by rw [F.map_comp, G.map_comp]

/-- A natural transformation between covariant functors. -/
structure NatTrans {C D : SmallCat} (F G : CatFunctor C D) where
  app : (X : C.Obj) → D.Hom (F.obj X) (G.obj X)
  naturality : ∀ {X Y} (f : C.Hom X Y),
    D.comp (app Y) (F.map f) = D.comp (G.map f) (app X)

/-- A `Type`-valued presheaf (contravariant functor `Cᵒᵖ → Type`). -/
structure ContraFunctor (C : SmallCat) where
  obj : C.Obj → Type
  map : {X Y : C.Obj} → C.Hom X Y → obj Y → obj X
  map_id : ∀ X (g : obj X), map (C.id X) g = g
  map_comp : ∀ {X Y Z} (v : C.Hom Y Z) (u : C.Hom X Y) (g : obj Z),
    map (C.comp v u) g = map u (map v g)

/-- A `Type`-valued copresheaf (covariant functor `C → Type`). -/
structure CovFunctor (C : SmallCat) where
  obj : C.Obj → Type
  map : {X Y : C.Obj} → C.Hom X Y → obj X → obj Y
  map_id : ∀ X (x : obj X), map (C.id X) x = x
  map_comp : ∀ {X Y Z} (v : C.Hom Y Z) (u : C.Hom X Y) (x : obj X),
    map (C.comp v u) x = map v (map u x)

/-- The representable presheaf `c ↦ D.Hom (f c) d`. -/
def repContra {C D : SmallCat} (f : CatFunctor C D) (d : D.Obj) : ContraFunctor C where
  obj c := D.Hom (f.obj c) d
  map u g := D.comp g (f.map u)
  map_id c g := by rw [f.map_id, D.comp_id]
  map_comp v u g := by rw [f.map_comp, D.comp_assoc]

/-- The representable presheaf `c₀ ↦ C.Hom c₀ c`. -/
def repContraSelf (C : SmallCat) (c : C.Obj) : ContraFunctor C where
  obj c₀ := C.Hom c₀ c
  map u g := C.comp g u
  map_id _ g := C.comp_id g
  map_comp v u g := (C.comp_assoc g v u).symm

/-- A coend wedge (dinatural transformation) from `G ⊗ X` to `Y` in `M`. -/
structure CoendWedge (C M : SmallCat) (G : ContraFunctor C)
    (X : CatFunctor C M) (Y : M.Obj) where
  app : (c : C.Obj) → G.obj c → M.Hom (X.obj c) Y
  dinatural : ∀ {c₀ c₁ : C.Obj} (u : C.Hom c₀ c₁) (g : G.obj c₁),
    app c₀ (G.map u g) = M.comp (app c₁ g) (X.map u)

/-- Post-composition of a coend wedge with a morphism `h : E → Y` in `M`. -/
def CoendWedge.postComp {C M : SmallCat} {G : ContraFunctor C}
    {X : CatFunctor C M} {E Y : M.Obj}
    (w : CoendWedge C M G X E) (h : M.Hom E Y) : CoendWedge C M G X Y where
  app c g := M.comp h (w.app c g)
  dinatural u g := by rw [w.dinatural u g, M.comp_assoc]

/-- Universal property of an object `E : M.Obj` being the coend `∫ᶜ G(c) ⊗ X(c)`. -/
structure IsCoend (C M : SmallCat) (G : ContraFunctor C)
    (X : CatFunctor C M) (E : M.Obj) where
  unit : CoendWedge C M G X E
  univ : (Y : M.Obj) → Equiv (M.Hom E Y) (CoendWedge C M G X Y)
  univ_toFun : ∀ (Y : M.Obj) (h : M.Hom E Y), univ Y h = unit.postComp h

/-! ## Section 2: The Two-Sided Simplicial Bar Construction `B_•(G, C, X)` -/

/-- An `n`-simplex of the two-sided bar construction `B_n(G, C, X)`:
a composable chain `c₀ → c₁ → ⋯ → c_n` in `C` with `g ∈ G(c_n)` and `x ∈ X(c₀)`. -/
structure BarElem (C : SmallCat) (G : ContraFunctor C) (X : CovFunctor C) (n : Nat) where
  obj : Fin (n + 1) → C.Obj
  mor : (i : Fin n) → C.Hom (obj ⟨i.1, by omega⟩) (obj ⟨i.1 + 1, by omega⟩)
  g : G.obj (obj ⟨n, by omega⟩)
  x : X.obj (obj ⟨0, by omega⟩)

/-- Helper to transport a `C.Hom` along object equalities. -/
def homCast {C : SmallCat} {X Y X' Y' : C.Obj}
    (hX : X = X') (hY : Y = Y') (f : C.Hom X Y) : C.Hom X' Y' :=
  hX ▸ hY ▸ f

/-- The `k`-th face map `d_k : B_{n+1}(G, C, X) → B_n(G, C, X)` for `k : Fin (n + 2)`. -/
def barFace {C : SmallCat} {G : ContraFunctor C} {X : CovFunctor C} {n : Nat}
    (k : Fin (n + 2)) (b : BarElem C G X (n + 1)) : BarElem C G X n :=
  if hk0 : k.1 = 0 then
    { obj := fun i => b.obj ⟨i.1 + 1, by omega⟩
      mor := fun i => b.mor ⟨i.1 + 1, by omega⟩
      g := b.g
      x := X.map (b.mor ⟨0, by omega⟩) b.x }
  else if hkn : k.1 = n + 1 then
    { obj := fun i => b.obj ⟨i.1, by omega⟩
      mor := fun i => b.mor ⟨i.1, by omega⟩
      g := G.map (b.mor ⟨n, by omega⟩) b.g
      x := b.x }
  else
    { obj := fun i =>
        if i.1 < k.1 then b.obj ⟨i.1, by omega⟩ else b.obj ⟨i.1 + 1, by omega⟩
      mor := fun i =>
        if hlt : i.1 + 1 < k.1 then
          homCast (by simp only [show i.1 < k.1 by omega, ite_true])
                  (by simp only [hlt, ite_true])
                  (b.mor ⟨i.1, by omega⟩)
        else if heq : i.1 + 1 = k.1 then
          homCast (by simp only [show i.1 < k.1 by omega, ite_true])
                  (by simp only [show ¬(i.1 + 1 < k.1) by omega, ite_false])
                  (C.comp (b.mor ⟨i.1 + 1, by omega⟩) (b.mor ⟨i.1, by omega⟩))
        else
          homCast (by simp only [show ¬(i.1 < k.1) by omega, ite_false])
                  (by simp only [show ¬(i.1 + 1 < k.1) by omega, ite_false])
                  (b.mor ⟨i.1 + 1, by omega⟩)
      g := Eq.ndrec b.g (by
        have hnk : ¬(n < k.1) := by omega
        simp only [hnk, ite_false])
      x := Eq.ndrec b.x (by
        have h0k : 0 < k.1 := by omega
        simp only [h0k, ite_true]) }

/-- The `k`-th degeneracy map `s_k : B_n(G, C, X) → B_{n+1}(G, C, X)` for `k : Fin (n + 1)`. -/
def barDegen {C : SmallCat} {G : ContraFunctor C} {X : CovFunctor C} {n : Nat}
    (k : Fin (n + 1)) (b : BarElem C G X n) : BarElem C G X (n + 1) :=
  { obj := fun i =>
      if h : i.1 ≤ k.1 then b.obj ⟨i.1, by have := k.2; omega⟩ else b.obj ⟨i.1 - 1, by have := i.2; omega⟩
    mor := fun i =>
      if hlt : i.1 < k.1 then
        homCast (by dsimp only; rw [dif_pos (Nat.le_of_lt hlt)])
                (by dsimp only; rw [dif_pos (Nat.succ_le_of_lt hlt)])
                (b.mor ⟨i.1, by have := k.2; omega⟩)
      else if heq : i.1 = k.1 then
        homCast (by dsimp only; rw [dif_pos (Nat.le_of_eq heq)])
                (by dsimp only; rw [dif_neg (by omega)]; rfl)
                (C.id (b.obj i))
      else
        homCast (by dsimp only; rw [dif_neg (by omega)])
                (by
                  have h1 : ¬(i.1 + 1 ≤ k.1) := by omega
                  dsimp only; rw [dif_neg h1]
                  congr 1; apply Fin.ext; dsimp only; omega)
                (b.mor ⟨i.1 - 1, by have := i.2; omega⟩)
    g := Eq.ndrec b.g (by
      dsimp only
      rw [dif_neg (Nat.not_le.mpr k.2)]
      rfl)
    x := Eq.ndrec b.x (by
      dsimp only
      rw [dif_pos (Nat.zero_le k.1)]) }

/-- The coequalizer relation on `B₀(G, C, X)` generated by `d₀, d₁ : B₁ → B₀`. -/
def BarPi0Rel (C : SmallCat) (G : ContraFunctor C) (X : CovFunctor C)
    (a b : BarElem C G X 0) : Prop :=
  ∃ e : BarElem C G X 1, barFace ⟨0, by omega⟩ e = a ∧ barFace ⟨1, by omega⟩ e = b

/-- `π₀` of the two-sided bar construction `B_•(G, C, X)`. -/
def BarPi0 (C : SmallCat) (G : ContraFunctor C) (X : CovFunctor C) : Type :=
  Quot (BarPi0Rel C G X)

/-- The ordinary `Type`-valued coend `∫ᶜ G(c) × X(c)` as a quotient of `Σ c, G c × X c`. -/
def TypeCoendRel (C : SmallCat) (G : ContraFunctor C) (X : CovFunctor C)
    (a b : Sigma fun c : C.Obj => G.obj c × X.obj c) : Prop :=
  ∃ (c₀ c₁ : C.Obj) (u : C.Hom c₀ c₁) (g : G.obj c₁) (x : X.obj c₀),
    a = ⟨c₀, (G.map u g, x)⟩ ∧ b = ⟨c₁, (g, X.map u x)⟩

/-- Ordinary `Type`-valued coend `∫ᶜ G(c) × X(c)`. -/
def TypeCoend (C : SmallCat) (G : ContraFunctor C) (X : CovFunctor C) : Type :=
  Quot (TypeCoendRel C G X)

/-- Augmentation `ε : B₀(C(-, c), C, X) → X(c)` for the representable bar resolution. -/
def barAug {C : SmallCat} {X : CovFunctor C} (c : C.Obj)
    (b : BarElem C (repContraSelf C c) X 0) : X.obj c :=
  X.map b.g b.x

/-- Augmentation extra degeneracy `s_{-1}^{aug} : X(c) → B₀(C(-, c), C, X)`. -/
def barExtraDegenAug {C : SmallCat} {X : CovFunctor C} (c : C.Obj)
    (x : X.obj c) : BarElem C (repContraSelf C c) X 0 where
  obj _ := c
  mor i := Fin.elim0 i
  g := C.id c
  x := x

/-- Extra degeneracy `s_{-1} : B_n(C(-, c), C, X) → B_{n+1}(C(-, c), C, X)`
providing a contracting homotopy for the representable bar resolution. -/
def barExtraDegen {C : SmallCat} {X : CovFunctor C} (c : C.Obj) {n : Nat}
    (b : BarElem C (repContraSelf C c) X n) :
    BarElem C (repContraSelf C c) X (n + 1) where
  obj i := if h : i.1 ≤ n then b.obj ⟨i.1, Nat.lt_succ_of_le h⟩ else c
  mor i :=
    if hlt : i.1 < n then
      homCast (by dsimp only; rw [dif_pos (Nat.le_of_lt hlt)])
              (by dsimp only; rw [dif_pos (Nat.succ_le_of_lt hlt)])
              (b.mor ⟨i.1, hlt⟩)
    else
      homCast (by
                have hle : i.1 ≤ n := Nat.le_of_lt_succ i.2
                have heq : i.1 = n := Nat.le_antisymm hle (Nat.not_lt.mp hlt)
                dsimp only
                rw [dif_pos hle]
                congr 1; apply Fin.ext; exact heq.symm)
              (by
                have hgt : ¬(i.1 + 1 ≤ n) := by have := i.2; omega
                dsimp only
                rw [dif_neg hgt])
              b.g
  g := Eq.ndrec (motive := (repContraSelf C c).obj) (C.id c) (by
    dsimp only
    rw [dif_neg (Nat.not_succ_le_self n)])
  x := Eq.ndrec b.x (by
    dsimp only
    rw [dif_pos (Nat.zero_le n)])

/-- Functorial action of `D` on the derived left Kan extension `B_n(D(f(-), d), C, X)`. -/
def barLanMapD {C D : SmallCat} (f : CatFunctor C D) (X : CovFunctor C)
    {d₁ d₂ : D.Obj} (v : D.Hom d₁ d₂) {n : Nat}
    (b : BarElem C (repContra f d₁) X n) : BarElem C (repContra f d₂) X n where
  obj := b.obj
  mor := b.mor
  g := D.comp v b.g
  x := b.x

/-- Induced simplicial map `B_n(G, C, X) → B_n(G, C, X')` from a family `τ : X → X'`. -/
def barMapX {C : SmallCat} (G : ContraFunctor C) {X X' : CovFunctor C}
    (τ : (c : C.Obj) → X.obj c → X'.obj c) {n : Nat}
    (b : BarElem C G X n) : BarElem C G X' n where
  obj := b.obj
  mor := b.mor
  g := b.g
  x := τ (b.obj ⟨0, by omega⟩) b.x

/-! ## Section 3: Non-Negatively Graded Chain Complexes and Walking-Span Witness -/

/-- A non-negatively graded chain complex of abelian groups (`d_n : C_{n+1} → C_n`, `d_n ∘ d_{n+1} = 0`). -/
structure ChComplex where
  C : Nat → Type
  zero : (n : Nat) → C n
  add : {n : Nat} → C n → C n → C n
  neg : {n : Nat} → C n → C n
  add_assoc : ∀ {n} (x y z : C n), add (add x y) z = add x (add y z)
  zero_add : ∀ {n} (x : C n), add (zero n) x = x
  add_comm : ∀ {n} (x y : C n), add x y = add y x
  add_left_neg : ∀ {n} (x : C n), add (neg x) x = zero n
  d : (n : Nat) → C (n + 1) → C n
  d_add : ∀ n (x y : C (n + 1)), d n (add x y) = add (d n x) (d n y)
  d_d : ∀ n (x : C (n + 2)), d n (d (n + 1) x) = zero n

/-- A chain map between chain complexes. -/
structure ChMap (A B : ChComplex) where
  f : (n : Nat) → A.C n → B.C n
  f_add : ∀ n (x y : A.C n), f n (A.add x y) = B.add (f n x) (f n y)
  f_d : ∀ n (x : A.C (n + 1)), B.d n (f (n + 1) x) = f n (A.d n x)

/-- Predicate for `x : A.C n` being a cycle (`d_{n-1} x = 0` for `n ≥ 1`, always true for `n = 0`). -/
def IsChCycle (A : ChComplex) : (n : Nat) → A.C n → Prop
  | 0, _ => True
  | k + 1, x => A.d k x = A.zero k

/-- Cycles `Z_n(A)`. -/
def ChCycles (A : ChComplex) (n : Nat) : Type :=
  { x : A.C n // IsChCycle A n x }

/-- Homologous relation on `Z_n(A)`: `x ~ y` iff `x - y ∈ im(d_n : C_{n+1} → C_n)`. -/
def ChHomRel (A : ChComplex) (n : Nat) (x y : ChCycles A n) : Prop :=
  ∃ b : A.C (n + 1), A.d n b = A.add x.1 (A.neg y.1)

/-- Degree-`n` homology `H_n(A) = Z_n(A) / B_n(A)`. -/
def ChHomology (A : ChComplex) (n : Nat) : Type :=
  Quot (ChHomRel A n)

/-- Zero homology class `[0] ∈ H_n(A)`. -/
def chHomZero (A : ChComplex) (n : Nat) : ChHomology A n :=
  Quot.mk _ ⟨A.zero n, by
    cases n with
    | zero => trivial
    | succ k =>
      have h := A.d_add k (A.zero (k + 1)) (A.zero (k + 1))
      rw [A.zero_add] at h
      have h2 := congrArg (fun t => A.add (A.neg (A.d k (A.zero (k + 1)))) t) h
      rw [A.add_left_neg, ← A.add_assoc, A.add_left_neg, A.zero_add] at h2
      exact h2.symm⟩

/-- Induced map `H_n(φ) : H_n(A) → H_n(B)` on homology. -/
def chHomMap {A B : ChComplex} (φ : ChMap A B) (n : Nat) :
    ChHomology A n → ChHomology B n :=
  Quot.lift
    (fun z => Quot.mk _ ⟨φ.f n z.1, by
      cases n with
      | zero => trivial
      | succ k =>
        show B.d k (φ.f (k + 1) z.1) = B.zero k
        rw [φ.f_d, z.2]
        have h := φ.f_add k (A.zero k) (A.zero k)
        rw [A.zero_add] at h
        have h2 := congrArg (fun t => B.add (B.neg (φ.f k (A.zero k))) t) h
        rw [B.add_left_neg, ← B.add_assoc, B.add_left_neg, B.zero_add] at h2
        exact h2.symm⟩)
    (fun x y hxy => by
      rcases hxy with ⟨b, hb⟩
      apply Quot.sound
      refine ⟨φ.f (n + 1) b, ?_⟩
      rw [φ.f_d, hb, φ.f_add]
      have hf0 : φ.f n (A.zero n) = B.zero n := by
        have h := φ.f_add n (A.zero n) (A.zero n)
        rw [A.zero_add] at h
        have h2 := congrArg (fun t => B.add (B.neg (φ.f n (A.zero n))) t) h
        rw [B.add_left_neg, ← B.add_assoc, B.add_left_neg, B.zero_add] at h2
        exact h2.symm
      have hfneg : φ.f n (A.neg y.1) = B.neg (φ.f n y.1) := by
        have h := φ.f_add n (A.neg y.1) y.1
        rw [A.add_left_neg, hf0] at h
        have h2 := congrArg (fun t => B.add t (B.neg (φ.f n y.1))) h
        rw [B.zero_add, B.add_assoc, B.add_comm (φ.f n y.1), B.add_left_neg,
            B.add_comm _ (B.zero n), B.zero_add] at h2
        exact h2.symm
      rw [hfneg])

/-- A chain map is a quasi-isomorphism iff it induces bijections on all homology groups. -/
def IsQuasiIso {A B : ChComplex} (φ : ChMap A B) : Prop :=
  ∀ n : Nat, Function.Bijective (chHomMap φ n)

/-- Zero chain complex `0`. -/
def zeroCh : ChComplex where
  C _ := PUnit
  zero _ := PUnit.unit
  add _ _ := PUnit.unit
  neg _ := PUnit.unit
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_comm _ _ := rfl
  add_left_neg _ := rfl
  d _ _ := PUnit.unit
  d_add _ _ _ := rfl
  d_d _ _ := rfl

/-- `ℤ[0]`: integers concentrated in homological degree `0`. -/
def intDeg0Ch : ChComplex where
  C
    | 0 => Int
    | _ + 1 => PUnit
  zero
    | 0 => (0 : Int)
    | _ + 1 => PUnit.unit
  add {n} x y := match n, x, y with
    | 0, x, y => x + y
    | _ + 1, _, _ => PUnit.unit
  neg {n} x := match n, x with
    | 0, x => -x
    | _ + 1, _ => PUnit.unit
  add_assoc {n} x y z := match n, x, y, z with
    | 0, x, y, z => Int.add_assoc x y z
    | _ + 1, _, _, _ => rfl
  zero_add {n} x := match n, x with
    | 0, x => Int.zero_add x
    | _ + 1, _ => rfl
  add_comm {n} x y := match n, x, y with
    | 0, x, y => Int.add_comm x y
    | _ + 1, _, _ => rfl
  add_left_neg {n} x := match n, x with
    | 0, x => Int.add_left_neg x
    | _ + 1, _ => rfl
  d
    | 0, _ => (0 : Int)
    | _ + 1, _ => PUnit.unit
  d_add
    | 0, _, _ => rfl
    | _ + 1, _, _ => rfl
  d_d
    | 0, _ => rfl
    | _ + 1, _ => rfl

/-- `Cone(id_ℤ)`: `ℤ` in degrees `0, 1` with `d₀ = id_ℤ` (acyclic). -/
def coneIdCh : ChComplex where
  C
    | 0 => Int
    | 1 => Int
    | _ + 2 => PUnit
  zero
    | 0 => (0 : Int)
    | 1 => (0 : Int)
    | _ + 2 => PUnit.unit
  add {n} x y := match n, x, y with
    | 0, x, y => x + y
    | 1, x, y => x + y
    | _ + 2, _, _ => PUnit.unit
  neg {n} x := match n, x with
    | 0, x => -x
    | 1, x => -x
    | _ + 2, _ => PUnit.unit
  add_assoc {n} x y z := match n, x, y, z with
    | 0, x, y, z => Int.add_assoc x y z
    | 1, x, y, z => Int.add_assoc x y z
    | _ + 2, _, _, _ => rfl
  zero_add {n} x := match n, x with
    | 0, x => Int.zero_add x
    | 1, x => Int.zero_add x
    | _ + 2, _ => rfl
  add_comm {n} x y := match n, x, y with
    | 0, x, y => Int.add_comm x y
    | 1, x, y => Int.add_comm x y
    | _ + 2, _, _ => rfl
  add_left_neg {n} x := match n, x with
    | 0, x => Int.add_left_neg x
    | 1, x => Int.add_left_neg x
    | _ + 2, _ => rfl
  d
    | 0, x => x
    | 1, _ => (0 : Int)
    | _ + 2, _ => PUnit.unit
  d_add
    | 0, _, _ => rfl
    | 1, _, _ => rfl
    | _ + 2, _, _ => rfl
  d_d
    | 0, _ => rfl
    | 1, _ => rfl
    | _ + 2, _ => rfl

/-- Ordinary colimit (pushout) of the span `Cone(id_ℤ) ← ℤ[0] → Cone(id_ℤ)`:
degree `0` is `ℤ`, degree `1` is `ℤ × ℤ`, with `d₀(u, v) = u + v` (so `H₁ ≅ ℤ ≠ 0`). -/
def spanColimPrimeCh : ChComplex where
  C
    | 0 => Int
    | 1 => Int × Int
    | _ + 2 => PUnit
  zero
    | 0 => (0 : Int)
    | 1 => ((0 : Int), (0 : Int))
    | _ + 2 => PUnit.unit
  add {n} x y := match n, x, y with
    | 0, x, y => x + y
    | 1, x, y => (x.1 + y.1, x.2 + y.2)
    | _ + 2, _, _ => PUnit.unit
  neg {n} x := match n, x with
    | 0, x => -x
    | 1, x => (-x.1, -x.2)
    | _ + 2, _ => PUnit.unit
  add_assoc {n} x y z := match n, x, y, z with
    | 0, x, y, z => Int.add_assoc x y z
    | 1, x, y, z => Prod.ext (Int.add_assoc x.1 y.1 z.1) (Int.add_assoc x.2 y.2 z.2)
    | _ + 2, _, _, _ => rfl
  zero_add {n} x := match n, x with
    | 0, x => Int.zero_add x
    | 1, x => Prod.ext (Int.zero_add x.1) (Int.zero_add x.2)
    | _ + 2, _ => rfl
  add_comm {n} x y := match n, x, y with
    | 0, x, y => Int.add_comm x y
    | 1, x, y => Prod.ext (Int.add_comm x.1 y.1) (Int.add_comm x.2 y.2)
    | _ + 2, _, _ => rfl
  add_left_neg {n} x := match n, x with
    | 0, x => Int.add_left_neg x
    | 1, x => Prod.ext (Int.add_left_neg x.1) (Int.add_left_neg x.2)
    | _ + 2, _ => rfl
  d
    | 0, x => x.1 + x.2
    | 1, _ => ((0 : Int), (0 : Int))
    | _ + 2, _ => PUnit.unit
  d_add
    | 0, x, y => by change (x.1 + y.1) + (x.2 + y.2) = (x.1 + x.2) + (y.1 + y.2); omega
    | 1, _, _ => rfl
    | _ + 2, _, _ => rfl
  d_d
    | 0, _ => rfl
    | 1, _ => rfl
    | _ + 2, _ => rfl

/-- Normalized bar homotopy colimit (homotopy pushout) of a span `L ← M → R`
of chain complexes: `C₀ = L₀ × R₀`, `C_{n+1} = L_{n+1} × R_{n+1} × M_n`, with
`d₀(l, r, m) = (d_L l + i_L m, d_R r - i_R m)` and
`d_{n+1}(l, r, m) = (d_L l + i_L m, d_R r - i_R m, -d_M m)`. -/
def spanHocolim (M L R : ChComplex) (iL : ChMap M L) (iR : ChMap M R) : ChComplex where
  C
    | 0 => L.C 0 × R.C 0
    | n + 1 => L.C (n + 1) × R.C (n + 1) × M.C n
  zero
    | 0 => (L.zero 0, R.zero 0)
    | n + 1 => (L.zero (n + 1), R.zero (n + 1), M.zero n)
  add {n} x y := match n, x, y with
    | 0, x, y => (L.add x.1 y.1, R.add x.2 y.2)
    | _ + 1, x, y => (L.add x.1 y.1, R.add x.2.1 y.2.1, M.add x.2.2 y.2.2)
  neg {n} x := match n, x with
    | 0, x => (L.neg x.1, R.neg x.2)
    | _ + 1, x => (L.neg x.1, R.neg x.2.1, M.neg x.2.2)
  add_assoc {n} x y z := match n, x, y, z with
    | 0, _, _, _ => Prod.ext (L.add_assoc _ _ _) (R.add_assoc _ _ _)
    | _ + 1, _, _, _ =>
      Prod.ext (L.add_assoc _ _ _) (Prod.ext (R.add_assoc _ _ _) (M.add_assoc _ _ _))
  zero_add {n} x := match n, x with
    | 0, _ => Prod.ext (L.zero_add _) (R.zero_add _)
    | _ + 1, _ => Prod.ext (L.zero_add _) (Prod.ext (R.zero_add _) (M.zero_add _))
  add_comm {n} x y := match n, x, y with
    | 0, _, _ => Prod.ext (L.add_comm _ _) (R.add_comm _ _)
    | _ + 1, _, _ => Prod.ext (L.add_comm _ _) (Prod.ext (R.add_comm _ _) (M.add_comm _ _))
  add_left_neg {n} x := match n, x with
    | 0, _ => Prod.ext (L.add_left_neg _) (R.add_left_neg _)
    | _ + 1, _ => Prod.ext (L.add_left_neg _) (Prod.ext (R.add_left_neg _) (M.add_left_neg _))
  d
    | 0, x => (L.add (L.d 0 x.1) (iL.f 0 x.2.2), R.add (R.d 0 x.2.1) (R.neg (iR.f 0 x.2.2)))
    | k + 1, x =>
      (L.add (L.d (k + 1) x.1) (iL.f (k + 1) x.2.2),
       R.add (R.d (k + 1) x.2.1) (R.neg (iR.f (k + 1) x.2.2)),
       M.neg (M.d k x.2.2))
  d_add n x y := by
    have ch_neg_add : ∀ (A : ChComplex) (k : Nat) (a b : A.C k),
        A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
      intro A k a b
      have h1 : A.add (A.add (A.neg a) (A.neg b)) (A.add a b) = A.zero k := by
        rw [A.add_assoc, ← A.add_assoc (A.neg b), A.add_comm (A.neg b) a,
            A.add_assoc, A.add_left_neg, A.add_comm _ (A.zero _), A.zero_add, A.add_left_neg]
      have h2 := congrArg (fun t => A.add t (A.neg (A.add a b))) h1
      rw [A.zero_add, A.add_assoc, A.add_comm (A.add a b), A.add_left_neg,
          A.add_comm _ (A.zero _), A.zero_add] at h2
      exact h2.symm
    cases n with
    | zero =>
      dsimp only
      apply Prod.ext
      · rw [L.d_add, iL.f_add, L.add_assoc, ← L.add_assoc (L.d 0 y.1),
            L.add_comm (L.d 0 y.1), L.add_assoc, ← L.add_assoc]
      · rw [R.d_add, iR.f_add, ch_neg_add R 0, R.add_assoc, ← R.add_assoc (R.d 0 y.2.1),
            R.add_comm (R.d 0 y.2.1), R.add_assoc, ← R.add_assoc]
    | succ k =>
      dsimp only
      apply Prod.ext
      · rw [L.d_add, iL.f_add, L.add_assoc, ← L.add_assoc (L.d (k + 1) y.1),
            L.add_comm (L.d (k + 1) y.1), L.add_assoc, ← L.add_assoc]
      · apply Prod.ext
        · rw [R.d_add, iR.f_add, ch_neg_add R (k + 1), R.add_assoc, ← R.add_assoc (R.d (k + 1) y.2.1),
              R.add_comm (R.d (k + 1) y.2.1), R.add_assoc, ← R.add_assoc]
        · rw [M.d_add, ch_neg_add M k]
  d_d n x := by
    have ch_map_neg : ∀ (A B : ChComplex) (φ : ChMap A B) (k : Nat) (u : A.C k),
        φ.f k (A.neg u) = B.neg (φ.f k u) := by
      intro A B φ k u
      have hf0 : φ.f k (A.zero k) = B.zero k := by
        have h := φ.f_add k (A.zero k) (A.zero k)
        rw [A.zero_add] at h
        have h2 := congrArg (fun t => B.add (B.neg (φ.f k (A.zero k))) t) h
        rw [B.add_left_neg, ← B.add_assoc, B.add_left_neg, B.zero_add] at h2
        exact h2.symm
      have h := φ.f_add k (A.neg u) u
      rw [A.add_left_neg, hf0] at h
      have h2 := congrArg (fun t => B.add t (B.neg (φ.f k u))) h
      rw [B.zero_add, B.add_assoc, B.add_comm (φ.f k u), B.add_left_neg,
          B.add_comm _ (B.zero k), B.zero_add] at h2
      exact h2.symm
    have ch_d_neg : ∀ (A : ChComplex) (k : Nat) (u : A.C (k + 1)),
        A.d k (A.neg u) = A.neg (A.d k u) := by
      intro A k u
      have hd0 : A.d k (A.zero (k + 1)) = A.zero k := by
        have h := A.d_add k (A.zero (k + 1)) (A.zero (k + 1))
        rw [A.zero_add] at h
        have h2 := congrArg (fun t => A.add (A.neg (A.d k (A.zero (k + 1)))) t) h
        rw [A.add_left_neg, ← A.add_assoc, A.add_left_neg, A.zero_add] at h2
        exact h2.symm
      have h := A.d_add k (A.neg u) u
      rw [A.add_left_neg, hd0] at h
      have h2 := congrArg (fun t => A.add t (A.neg (A.d k u))) h
      rw [A.zero_add, A.add_assoc, A.add_comm (A.d k u), A.add_left_neg,
          A.add_comm _ (A.zero _), A.zero_add] at h2
      exact h2.symm
    have ch_neg_zero : ∀ (A : ChComplex) (k : Nat), A.neg (A.zero k) = A.zero k := by
      intro A k
      have h := A.add_left_neg (A.zero k)
      rw [A.add_comm, A.zero_add] at h
      exact h
    have ch_neg_neg : ∀ (A : ChComplex) (k : Nat) (u : A.C k), A.neg (A.neg u) = u := by
      intro A k u
      have h := congrArg (fun t => A.add (A.neg (A.neg u)) t) (A.add_left_neg u)
      rw [A.add_comm _ (A.zero k), A.zero_add, ← A.add_assoc, A.add_left_neg, A.zero_add] at h
      exact h.symm
    cases n with
    | zero =>
      dsimp only
      apply Prod.ext
      · rw [L.d_add, L.d_d, L.zero_add, ch_map_neg M L iL, iL.f_d, L.add_comm, L.add_left_neg]
      · rw [R.d_add, R.d_d, R.zero_add, ch_d_neg R, ch_map_neg M R iR, ch_neg_neg R, iR.f_d,
            R.add_left_neg]
    | succ k =>
      dsimp only
      apply Prod.ext
      · rw [L.d_add, L.d_d, L.zero_add, ch_map_neg M L iL, iL.f_d, L.add_comm, L.add_left_neg]
      · apply Prod.ext
        · rw [R.d_add, R.d_d, R.zero_add, ch_d_neg R, ch_map_neg M R iR, ch_neg_neg R, iR.f_d,
              R.add_left_neg]
        · rw [ch_d_neg M, M.d_d, ch_neg_zero M, ch_neg_zero M]

/-- Zero chain map `A → 0`. -/
def chMapToZero (A : ChComplex) : ChMap A zeroCh where
  f _ _ := PUnit.unit
  f_add _ _ _ := rfl
  f_d _ _ := rfl

/-- Identity chain map `A → A`. -/
def idChMap (A : ChComplex) : ChMap A A where
  f _ x := x
  f_add _ _ _ := rfl
  f_d _ _ := rfl

/-- Inclusion `ℤ[0] ↪ Cone(id_ℤ)` in degree `0`. -/
def incDeg0ToCone : ChMap intDeg0Ch coneIdCh where
  f
    | 0, x => x
    | 1, _ => (0 : Int)
    | _ + 2, _ => PUnit.unit
  f_add
    | 0, _, _ => rfl
    | 1, _, _ => rfl
    | _ + 2, _, _ => rfl
  f_d
    | 0, _ => rfl
    | 1, _ => rfl
    | _ + 2, _ => rfl

/-- Induced map on homotopy colimits `spanHocolim X' → spanHocolim X` for a span morphism. -/
def spanHocolimMap {M L R M' L' R' : ChComplex}
    {iL : ChMap M L} {iR : ChMap M R} {iL' : ChMap M' L'} {iR' : ChMap M' R'}
    (τM : ChMap M M') (τL : ChMap L L') (τR : ChMap R R')
    (hL : ∀ n x, τL.f n (iL.f n x) = iL'.f n (τM.f n x))
    (hR : ∀ n x, τR.f n (iR.f n x) = iR'.f n (τM.f n x)) :
    ChMap (spanHocolim M L R iL iR) (spanHocolim M' L' R' iL' iR') where
  f
    | 0, x => (τL.f 0 x.1, τR.f 0 x.2)
    | k + 1, x => (τL.f (k + 1) x.1, τR.f (k + 1) x.2.1, τM.f k x.2.2)
  f_add n x y := match n, x, y with
    | 0, _, _ => Prod.ext (τL.f_add 0 _ _) (τR.f_add 0 _ _)
    | k + 1, _, _ =>
      Prod.ext (τL.f_add (k + 1) _ _) (Prod.ext (τR.f_add (k + 1) _ _) (τM.f_add k _ _))
  f_d n x := by
    have ch_map_neg : ∀ (A B : ChComplex) (φ : ChMap A B) (k : Nat) (u : A.C k),
        φ.f k (A.neg u) = B.neg (φ.f k u) := by
      intro A B φ k u
      have hf0 : φ.f k (A.zero k) = B.zero k := by
        have h := φ.f_add k (A.zero k) (A.zero k)
        rw [A.zero_add] at h
        have h2 := congrArg (fun t => B.add (B.neg (φ.f k (A.zero k))) t) h
        rw [B.add_left_neg, ← B.add_assoc, B.add_left_neg, B.zero_add] at h2
        exact h2.symm
      have h := φ.f_add k (A.neg u) u
      rw [A.add_left_neg, hf0] at h
      have h2 := congrArg (fun t => B.add t (B.neg (φ.f k u))) h
      rw [B.zero_add, B.add_assoc, B.add_comm (φ.f k u), B.add_left_neg,
          B.add_comm _ (B.zero k), B.zero_add] at h2
      exact h2.symm
    cases n with
    | zero =>
      apply Prod.ext
      · show L'.add (L'.d 0 (τL.f 1 x.1)) (iL'.f 0 (τM.f 0 x.2.2)) =
          τL.f 0 (L.add (L.d 0 x.1) (iL.f 0 x.2.2))
        rw [τL.f_add, τL.f_d, hL]
      · show R'.add (R'.d 0 (τR.f 1 x.2.1)) (R'.neg (iR'.f 0 (τM.f 0 x.2.2))) =
          τR.f 0 (R.add (R.d 0 x.2.1) (R.neg (iR.f 0 x.2.2)))
        rw [τR.f_add, τR.f_d, ch_map_neg R R' τR, hR]
    | succ k =>
      apply Prod.ext
      · show L'.add (L'.d (k + 1) (τL.f (k + 2) x.1)) (iL'.f (k + 1) (τM.f (k + 1) x.2.2)) =
          τL.f (k + 1) (L.add (L.d (k + 1) x.1) (iL.f (k + 1) x.2.2))
        rw [τL.f_add, τL.f_d, hL]
      · apply Prod.ext
        · show R'.add (R'.d (k + 1) (τR.f (k + 2) x.2.1)) (R'.neg (iR'.f (k + 1) (τM.f (k + 1) x.2.2))) =
            τR.f (k + 1) (R.add (R.d (k + 1) x.2.1) (R.neg (iR.f (k + 1) x.2.2)))
          rw [τR.f_add, τR.f_d, ch_map_neg R R' τR, hR]
        · show M'.neg (M'.d k (τM.f (k + 1) x.2.2)) = τM.f k (M.neg (M.d k x.2.2))
          rw [ch_map_neg M M' τM, τM.f_d]

/-! ## Section 4: Main Theorem -/

/-- **Main Theorem (MathOverflow 295117)**:
1. **Coend formula for left Kan extension (`f_! ⊣ f^*`)**: For arbitrary small categories
   `C, D, M`, functor `f : C → D`, and `X : C → M`, pointwise coends
   `E(d) = ∫ᶜ D(f(c), d) ⊗ X(c)` assemble into a functor `lan : D → M` left adjoint to
   restriction along `f`, with natural bijection `NatTrans lan Y ≃ NatTrans X (Y ∘ f)`.
2. **Two-sided bar construction `B_•(G, C, X)` (homotopy coend) for derived left Kan extension**:
   For arbitrary small categories `C, D`, functor `f : C → D`, presheaf `G : Cᵒᵖ → Type`,
   and copresheaf `X : C → Type`:
   - `B_•(G, C, X)` satisfies the simplicial identities (`d_i d_j = d_{j-1} d_i`,
     `s_i s_j = s_{j+1} s_i`, and `d_j s_j = id = d_{j+1} s_j`);
   - `π₀(B_•(G, C, X))` is canonically equivalent to the ordinary coend `∫ᶜ G(c) × X(c)`;
   - For `G = C(-, c)`, the augmented bar construction `B_•(C(-, c), C, X) → X(c)` admits
     an extra degeneracy `s_{-1}` (`ε ∘ s_{-1}^{aug} = id`, `d_{n+1} ∘ s_{-1} = id`);
   - The derived left Kan extension `d ↦ B_n(D(f(-), d), C, X)` is functorial in `d ∈ D`
     and levelwise invariant under pointwise equivalences `X ≃ X'`.
3. **Failure of naive coend vs. success of homotopy coend (chain-complex witness)**:
   On the walking span `left ← mid → right`, the natural transformation
   `(Cone(id_ℤ) ← ℤ[0] → Cone(id_ℤ)) ⇒ (0 ← ℤ[0] → 0)` is a pointwise quasi-isomorphism,
   yet the induced map on ordinary colimits/coends `spanColimPrimeCh → 0` is NOT a
   quasi-isomorphism (since `H₁(spanColimPrimeCh) ≠ 0`), whereas the induced map on homotopy
   coends (normalized bar total complexes) IS a quasi-isomorphism.
4. **Non-degenerate positive witness**: There exist `C, G, X` where the ordinary coend
   `TypeCoend C G X` has at least two distinct elements. -/
theorem main :
    -- Clause 1: Coend formula for left Kan extension (f_! ⊣ f^*)
    (∀ (C D M : SmallCat) (f : CatFunctor C D) (X : CatFunctor C M)
       (E : D.Obj → M.Obj)
       (_hE : ∀ d : D.Obj, IsCoend C M (repContra f d) X (E d)),
       ∃ (lan : CatFunctor D M),
         (∀ d, lan.obj d = E d) ∧
         (∀ Y : CatFunctor D M,
           Nonempty (Equiv (NatTrans lan Y) (NatTrans X (compFunctor Y f))))) ∧
    -- Clause 2: Two-sided bar construction (homotopy coend) properties
    ((∀ (C : SmallCat) (G : ContraFunctor C) (X : CovFunctor C) (n : Nat)
        (i : Fin (n + 2)) (j : Fin (n + 3)) (hij : i.1 < j.1)
        (b : BarElem C G X (n + 2)),
        barFace i (barFace j b) =
          barFace ⟨j.1 - 1, by omega⟩ (barFace ⟨i.1, by omega⟩ b)) ∧
     (∀ (C : SmallCat) (G : ContraFunctor C) (X : CovFunctor C) (n : Nat)
        (i : Fin (n + 2)) (j : Fin (n + 1)) (hij : i.1 ≤ j.1)
        (b : BarElem C G X n),
        barDegen i (barDegen j b) =
          barDegen ⟨j.1 + 1, by omega⟩ (barDegen ⟨i.1, by omega⟩ b)) ∧
     (∀ (C : SmallCat) (G : ContraFunctor C) (X : CovFunctor C) (n : Nat)
        (j : Fin (n + 1)) (b : BarElem C G X n),
        barFace ⟨j.1, by omega⟩ (barDegen j b) = b ∧
        barFace ⟨j.1 + 1, by omega⟩ (barDegen j b) = b) ∧
     (∀ (C : SmallCat) (G : ContraFunctor C) (X : CovFunctor C),
        Nonempty (Equiv (BarPi0 C G X) (TypeCoend C G X))) ∧
     (∀ (C : SmallCat) (X : CovFunctor C) (c : C.Obj),
        (∀ x : X.obj c, barAug c (barExtraDegenAug c x) = x) ∧
        (∀ (n : Nat) (b : BarElem C (repContraSelf C c) X n),
          barFace ⟨n + 1, by omega⟩ (barExtraDegen c b) = b)) ∧
     (∀ (C D : SmallCat) (f : CatFunctor C D) (X X' : CovFunctor C)
        (τ : (c : C.Obj) → Equiv (X.obj c) (X'.obj c))
        (d : D.Obj) (n : Nat),
        Function.Bijective (barMapX (repContra f d) (fun c => (τ c).toFun) (n := n)) ∧
        (∀ {d₁ d₂ d₃ : D.Obj} (w : D.Hom d₂ d₃) (v : D.Hom d₁ d₂)
           (b : BarElem C (repContra f d₁) X n),
          barLanMapD f X (D.comp w v) b = barLanMapD f X w (barLanMapD f X v b)))) ∧
    -- Clause 3: Negative witness — naive coend fails while homotopy coend succeeds
    (IsQuasiIso (idChMap intDeg0Ch) ∧
     IsQuasiIso (chMapToZero coneIdCh) ∧
     ¬ IsQuasiIso (chMapToZero spanColimPrimeCh) ∧
     (∃ z : ChHomology spanColimPrimeCh 1, z ≠ chHomZero spanColimPrimeCh 1) ∧
     IsQuasiIso (spanHocolimMap
       (iL := incDeg0ToCone) (iR := incDeg0ToCone)
       (iL' := chMapToZero intDeg0Ch) (iR' := chMapToZero intDeg0Ch)
       (idChMap intDeg0Ch) (chMapToZero coneIdCh) (chMapToZero coneIdCh)
       (fun _ _ => rfl) (fun _ _ => rfl))) ∧
    -- Clause 4: Non-degenerate positive witness for coend
    (∃ (C : SmallCat) (G : ContraFunctor C) (X : CovFunctor C)
       (a b : TypeCoend C G X), a ≠ b) := by
  sorry

end OMA.S_mo_295117
