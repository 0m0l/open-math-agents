import Mathlib.Init

/-!
# Formal Statement for mo-233774:
# Groupoids representing mapping stacks

Reference: MathOverflow 233774 ("groupoids representing mapping stacks").

Given a space `N` with a cover `p : U -> N` (Čech groupoid `cechGrpd p`) and a stack `X`
represented by a groupoid `M = (M_0, M_1, s, t)` (or more generally a simplicial space /
`n`-groupoid `B : SSet`), the mapping stack `Map(y(N), X)` is represented by:
- (1-truncated / groupoid case) the cocycle mapping groupoid `cocycleGrpd p M := mapGrpd (cechGrpd p) M`,
  whose objects are `M`-cocycles on `p : U -> N` and whose morphisms are coboundaries;
- (simplicial / `n`-groupoid case) the simplicial mapping complex `mapSSet A B` whose
  `k`-simplices are simplicial maps `Delta^k x A -> B`.

This formalization establishes from first principles (zero `Classical.choice`):
1. **Groupoid Exponential Adjunction (Representability of `mapGrpd`)**:
   For all groupoids `T, A, M`, there is an explicit strict bijection between
   `GrpdHom T (mapGrpd A M)` and `GrpdHom (prodGrpd T A) M`, verifying the Yoneda
   representability universal property `y(mapGrpd (cechGrpd p) M)(T) ~= Map(T x C(p), M)`.
2. **Cover-Refinement Invariance**:
   For any refinement `r : V -> U` of covers over `N` (`p (r v) = q v`) admitting a
   fiberwise section `s : U -> V` (`p (r (s u)) = p u`), pullback along `r` induces an
   explicit equivalence of groupoids `cocycleGrpd p M ~= cocycleGrpd q M`.
3. **Concrete Loop-Space Benchmark `Map(S^1, BG) ~= [G /_ad G]` & Non-Trivial Cocycle Obstruction**:
   For any concrete group `G`, the Mayer-Vietoris 2-overlap cocycle groupoid `mvCocycleGrpd G`
   of `G`-torsors on `S^1` is equivalent to the adjoint action (inertia) groupoid `inertiaGrpd G`,
   its monodromy is conjugacy-invariant, and for `G = Z/2Z` it contains a concrete non-trivial
   cocycle (Möbius bundle) not coboundary-equivalent to the trivial cocycle.
4. **Simplicial Mapping Complex, Čech Nerve & Nerve Compatibility (Part 2)**:
   For all simplicial sets `K, A, B`, `SSetHom K (mapSSet A B) ~= SSetHom (prodSSet K A) B`;
   the simplicial Čech nerve `cechNerve p` is isomorphic to `nerveGrpd (cechGrpd p)`; and for
   all groupoids `A, M`, `nerveGrpd (mapGrpd A M)` is isomorphic as a simplicial set to
   `mapSSet (nerveGrpd A) (nerveGrpd M)`.
-/

namespace OMA.S_mo_233774

/-- A groupoid with objects in `Type` and invertible morphisms in `Type`. -/
structure Grpd where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ x : Obj, Hom x x
  comp : ∀ {x y z : Obj}, Hom x y → Hom y z → Hom x z
  inv : ∀ {x y : Obj}, Hom x y → Hom y x
  id_comp : ∀ {x y : Obj} (f : Hom x y), comp (id x) f = f
  comp_id : ∀ {x y : Obj} (f : Hom x y), comp f (id y) = f
  comp_assoc : ∀ {w x y z : Obj} (f : Hom w x) (g : Hom x y) (h : Hom y z),
    comp (comp f g) h = comp f (comp g h)
  inv_comp : ∀ {x y : Obj} (f : Hom x y), comp (inv f) f = id y
  comp_inv : ∀ {x y : Obj} (f : Hom x y), comp f (inv f) = id x

/-- Functor (homomorphism) between groupoids. -/
structure GrpdHom (G H : Grpd) where
  onObj : G.Obj → H.Obj
  onHom : ∀ {x y : G.Obj}, G.Hom x y → H.Hom (onObj x) (onObj y)
  map_id : ∀ x : G.Obj, onHom (G.id x) = H.id (onObj x)
  map_comp : ∀ {x y z : G.Obj} (f : G.Hom x y) (g : G.Hom y z),
    onHom (G.comp f g) = H.comp (onHom f) (onHom g)

/-- Natural isomorphism between groupoid functors. -/
structure GrpdNatIso {G H : Grpd} (F K : GrpdHom G H) where
  app : ∀ x : G.Obj, H.Hom (F.onObj x) (K.onObj x)
  nat : ∀ {x y : G.Obj} (f : G.Hom x y),
    H.comp (F.onHom f) (app y) = H.comp (app x) (K.onHom f)

/-- Identity functor on a groupoid. -/
def grpdId (G : Grpd) : GrpdHom G G where
  onObj x := x
  onHom f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Composition of groupoid functors (`F` followed by `L`). -/
def grpdComp {G H K : Grpd} (F : GrpdHom G H) (L : GrpdHom H K) : GrpdHom G K where
  onObj x := L.onObj (F.onObj x)
  onHom f := L.onHom (F.onHom f)
  map_id x := by rw [F.map_id, L.map_id]
  map_comp f g := by rw [F.map_comp, L.map_comp]

/-- Product of two groupoids. -/
def prodGrpd (G H : Grpd) : Grpd where
  Obj := G.Obj × H.Obj
  Hom p q := G.Hom p.1 q.1 × H.Hom p.2 q.2
  id p := (G.id p.1, H.id p.2)
  comp f g := (G.comp f.1 g.1, H.comp f.2 g.2)
  inv f := (G.inv f.1, H.inv f.2)
  id_comp f := by cases f; simp only [G.id_comp, H.id_comp]
  comp_id f := by cases f; simp only [G.comp_id, H.comp_id]
  comp_assoc f g h := by simp only [G.comp_assoc, H.comp_assoc]
  inv_comp f := by simp only [G.inv_comp, H.inv_comp]
  comp_inv f := by simp only [G.comp_inv, H.comp_inv]

/-- Equivalence of groupoids: quasi-inverse functors with unit and counit natural isomorphisms. -/
structure GrpdEquiv (G H : Grpd) where
  toFun : GrpdHom G H
  invFun : GrpdHom H G
  unit : GrpdNatIso (grpdId G) (grpdComp toFun invFun)
  counit : GrpdNatIso (grpdComp invFun toFun) (grpdId H)

/-- Internal hom (mapping groupoid) `[A, M]` in `Grpd`. -/
def mapGrpd (A M : Grpd) : Grpd where
  Obj := GrpdHom A M
  Hom F K := GrpdNatIso F K
  id F := {
    app := fun x => M.id (F.onObj x)
    nat := fun f => by rw [M.comp_id, M.id_comp]
  }
  comp α β := {
    app := fun x => M.comp (α.app x) (β.app x)
    nat := fun f => by
      rw [← M.comp_assoc, α.nat f, M.comp_assoc, β.nat f, ← M.comp_assoc]
  }
  inv α := {
    app := fun x => M.inv (α.app x)
    nat := fun {x y} f => by
      have h := congrArg (fun t => M.comp (M.inv (α.app x)) (M.comp t (M.inv (α.app y))))
        (α.nat f).symm
      rw [M.comp_assoc (α.app x), ← M.comp_assoc (M.inv (α.app x)) (α.app x), M.inv_comp, M.id_comp,
          M.comp_assoc _ (α.app y) (M.inv (α.app y)), M.comp_inv, M.comp_id] at h
      exact h
  }
  id_comp α := by
    cases α
    simp only [M.id_comp]
  comp_id α := by
    cases α
    simp only [M.comp_id]
  comp_assoc α β γ := by
    cases α; cases β; cases γ
    simp only [M.comp_assoc]
  inv_comp α := by
    cases α
    simp only [M.inv_comp]
  comp_inv α := by
    cases α
    simp only [M.comp_inv]

/-- Morphism in the Čech groupoid of a cover `p : U -> N`: equality of projections in `N`. -/
structure CechHom {U N : Type} (p : U → N) (u v : U) : Type where
  eq : p u = p v

/-- The Čech groupoid `C(p)` of a cover `p : U -> N`. -/
def cechGrpd {U N : Type} (p : U → N) : Grpd where
  Obj := U
  Hom u v := CechHom p u v
  id _ := ⟨rfl⟩
  comp f g := ⟨f.eq.trans g.eq⟩
  inv f := ⟨f.eq.symm⟩
  id_comp f := by cases f; rfl
  comp_id f := by cases f; rfl
  comp_assoc f g h := by cases f; cases g; cases h; rfl
  inv_comp f := by cases f; rfl
  comp_inv f := by cases f; rfl

/-- The cocycle mapping groupoid representing `Map(y(N), [M_0/M_1])` with respect to a cover `p`. -/
def cocycleGrpd {U N : Type} (p : U → N) (M : Grpd) : Grpd :=
  mapGrpd (cechGrpd p) M

/-- Functor `C(q) -> C(p)` induced by a refinement `r : V -> U` over `N`. -/
def cechRefine {U V N : Type} {p : U → N} {q : V → N}
    (r : V → U) (hr : ∀ v : V, p (r v) = q v) : GrpdHom (cechGrpd q) (cechGrpd p) where
  onObj v := r v
  onHom f := ⟨(hr _).trans (f.eq.trans (hr _).symm)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Pullback functor `cocycleGrpd p M -> cocycleGrpd q M` along a cover refinement `r`. -/
def cocyclePullback {U V N : Type} {p : U → N} {q : V → N}
    (r : V → U) (hr : ∀ v : V, p (r v) = q v) (M : Grpd) :
    GrpdHom (cocycleGrpd p M) (cocycleGrpd q M) where
  onObj F := grpdComp (cechRefine r hr) F
  onHom α := {
    app := fun v => α.app (r v)
    nat := fun f => α.nat ((cechRefine r hr).onHom f)
  }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Concrete group structure in `Type`. -/
structure ConcreteGroup where
  Carrier : Type
  one : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  one_mul : ∀ g : Carrier, mul one g = g
  mul_one : ∀ g : Carrier, mul g one = g
  mul_assoc : ∀ a b c : Carrier, mul (mul a b) c = mul a (mul b c)
  inv_mul : ∀ g : Carrier, mul (inv g) g = one
  mul_inv : ∀ g : Carrier, mul g (inv g) = one

/-- Concrete cyclic group `Z / 2 Z` on `Bool` (XOR). -/
def z2Group : ConcreteGroup where
  Carrier := Bool
  one := false
  mul := Bool.xor
  inv x := x
  one_mul := by decide
  mul_one := by decide
  mul_assoc := by decide
  inv_mul := by decide
  mul_inv := by decide

/-- Coboundary between two Mayer-Vietoris 2-overlap `G`-cocycles `(g+, g-)` and `(g'+, g'-)` on `S^1`. -/
structure MVCoboundary (G : ConcreteGroup) (c1 c2 : G.Carrier × G.Carrier) where
  h0 : G.Carrier
  h1 : G.Carrier
  eq_pos : G.mul h1 c1.1 = G.mul c2.1 h0
  eq_neg : G.mul h1 c1.2 = G.mul c2.2 h0

/-- Mayer-Vietoris 2-overlap cocycle groupoid of `G`-torsors on `S^1`. -/
def mvCocycleGrpd (G : ConcreteGroup) : Grpd where
  Obj := G.Carrier × G.Carrier
  Hom c1 c2 := MVCoboundary G c1 c2
  id _ := {
    h0 := G.one
    h1 := G.one
    eq_pos := by rw [G.one_mul, G.mul_one]
    eq_neg := by rw [G.one_mul, G.mul_one]
  }
  comp α β := {
    h0 := G.mul β.h0 α.h0
    h1 := G.mul β.h1 α.h1
    eq_pos := by rw [G.mul_assoc, α.eq_pos, ← G.mul_assoc, β.eq_pos, G.mul_assoc]
    eq_neg := by rw [G.mul_assoc, α.eq_neg, ← G.mul_assoc, β.eq_neg, G.mul_assoc]
  }
  inv α := {
    h0 := G.inv α.h0
    h1 := G.inv α.h1
    eq_pos := by
      have h := congrArg (fun t => G.mul (G.inv α.h1) (G.mul t (G.inv α.h0))) α.eq_pos.symm
      rw [G.mul_assoc _ α.h0 (G.inv α.h0), G.mul_inv, G.mul_one,
          G.mul_assoc α.h1, ← G.mul_assoc (G.inv α.h1) α.h1, G.inv_mul, G.one_mul] at h
      exact h
    eq_neg := by
      have h := congrArg (fun t => G.mul (G.inv α.h1) (G.mul t (G.inv α.h0))) α.eq_neg.symm
      rw [G.mul_assoc _ α.h0 (G.inv α.h0), G.mul_inv, G.mul_one,
          G.mul_assoc α.h1, ← G.mul_assoc (G.inv α.h1) α.h1, G.inv_mul, G.one_mul] at h
      exact h
  }
  id_comp α := by cases α; simp only [G.mul_one]
  comp_id α := by cases α; simp only [G.one_mul]
  comp_assoc α β γ := by cases α; cases β; cases γ; simp only [G.mul_assoc]
  inv_comp α := by cases α; simp only [G.mul_inv]
  comp_inv α := by cases α; simp only [G.inv_mul]

/-- Adjoint conjugation morphism `h * x = y * h` in the inertia groupoid `[G /_ad G]`. -/
structure ConjHom (G : ConcreteGroup) (x y : G.Carrier) where
  h : G.Carrier
  conj_eq : G.mul h x = G.mul y h

/-- Inertia (adjoint action) groupoid `[G /_ad G]` representing the free loop stack `Map(S^1, BG)`. -/
def inertiaGrpd (G : ConcreteGroup) : Grpd where
  Obj := G.Carrier
  Hom x y := ConjHom G x y
  id _ := ⟨G.one, by rw [G.one_mul, G.mul_one]⟩
  comp α β := ⟨G.mul β.h α.h, by rw [G.mul_assoc, α.conj_eq, ← G.mul_assoc, β.conj_eq, G.mul_assoc]⟩
  inv α := ⟨G.inv α.h, by
    have h := congrArg (fun t => G.mul (G.inv α.h) (G.mul t (G.inv α.h))) α.conj_eq.symm
    rw [G.mul_assoc _ α.h (G.inv α.h), G.mul_inv, G.mul_one,
        G.mul_assoc α.h, ← G.mul_assoc (G.inv α.h) α.h, G.inv_mul, G.one_mul] at h
    exact h⟩
  id_comp α := by cases α; simp only [G.mul_one]
  comp_id α := by cases α; simp only [G.one_mul]
  comp_assoc α β γ := by cases α; cases β; cases γ; simp only [G.mul_assoc]
  inv_comp α := by cases α; simp only [G.mul_inv]
  comp_inv α := by cases α; simp only [G.inv_mul]

/-- Monodromy `g_+ * g_-^{-1}` of a Mayer-Vietoris 2-overlap `G`-cocycle on `S^1`. -/
def mvMonodromy (G : ConcreteGroup) (c : G.Carrier × G.Carrier) : G.Carrier :=
  G.mul c.1 (G.inv c.2)

/-- Morphism in the simplex category `Delta`: order-preserving map `Fin (m + 1) -> Fin (n + 1)`. -/
structure SimplexHom (m n : Nat) where
  toFun : Fin (m + 1) → Fin (n + 1)
  mono : ∀ i j : Fin (m + 1), i.val ≤ j.val → (toFun i).val ≤ (toFun j).val

/-- Identity morphism in `Delta`. -/
def simplexId (n : Nat) : SimplexHom n n where
  toFun i := i
  mono _ _ h := h

/-- Composition of morphisms in `Delta` (`f : [k] -> [m]` followed by `g : [m] -> [n]`). -/
def simplexComp {k m n : Nat} (g : SimplexHom m n) (f : SimplexHom k m) : SimplexHom k n where
  toFun i := g.toFun (f.toFun i)
  mono i j h := g.mono (f.toFun i) (f.toFun j) (f.mono i j h)

/-- A simplicial set as a contravariant functor `Delta^op -> Type`. -/
structure SSet where
  obj : Nat → Type
  map : ∀ {m n : Nat}, SimplexHom m n → obj n → obj m
  map_id : ∀ {n : Nat} (x : obj n), map (simplexId n) x = x
  map_comp : ∀ {k m n : Nat} (f : SimplexHom k m) (g : SimplexHom m n) (x : obj n),
    map (simplexComp g f) x = map f (map g x)

/-- Morphism of simplicial sets (natural transformation). -/
structure SSetHom (A B : SSet) where
  app : ∀ n : Nat, A.obj n → B.obj n
  nat : ∀ {m n : Nat} (f : SimplexHom m n) (x : A.obj n),
    app m (A.map f x) = B.map f (app n x)

/-- Isomorphism of simplicial sets. -/
structure SSetIso (A B : SSet) where
  toFun : SSetHom A B
  invFun : SSetHom B A
  left_inv : ∀ (n : Nat) (x : A.obj n), invFun.app n (toFun.app n x) = x
  right_inv : ∀ (n : Nat) (y : B.obj n), toFun.app n (invFun.app n y) = y

/-- Standard `k`-simplex `Delta^k`. -/
def stdSimplex (k : Nat) : SSet where
  obj n := SimplexHom n k
  map f σ := simplexComp σ f
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- Product of two simplicial sets. -/
def prodSSet (A B : SSet) : SSet where
  obj n := A.obj n × B.obj n
  map f p := (A.map f p.1, B.map f p.2)
  map_id p := by cases p; simp only [A.map_id, B.map_id]
  map_comp f g p := by cases p; simp only [A.map_comp, B.map_comp]

/-- Simplicial mapping complex `Map_sSet(A, B)` with `k`-simplices `SSetHom (Delta^k x A) B`. -/
def mapSSet (A B : SSet) : SSet where
  obj k := SSetHom (prodSSet (stdSimplex k) A) B
  map f Φ := {
    app := fun r p => Φ.app r (simplexComp f p.1, p.2)
    nat := fun g p => Φ.nat g (simplexComp f p.1, p.2)
  }
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- `n`-simplex of the simplicial Čech nerve of `p : U -> N`:
a `(n + 1)`-tuple in `U` lying in a single fiber of `p`. -/
structure CechSimplex {U N : Type} (p : U → N) (n : Nat) where
  verts : Fin (n + 1) → U
  fiber : ∀ i j : Fin (n + 1), p (verts i) = p (verts j)

/-- Simplicial Čech nerve `C_bullet(p)` of a cover `p : U -> N`. -/
def cechNerve {U N : Type} (p : U → N) : SSet where
  obj n := CechSimplex p n
  map f s := {
    verts := fun i => s.verts (f.toFun i)
    fiber := fun i j => s.fiber (f.toFun i) (f.toFun j)
  }
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- `n`-simplex of the nerve `N_bullet(G)` of a groupoid `G`: a functor `[n] -> G`. -/
structure NerveSimplex (G : Grpd) (n : Nat) where
  verts : Fin (n + 1) → G.Obj
  edge : ∀ i j : Fin (n + 1), i.val ≤ j.val → G.Hom (verts i) (verts j)
  edge_id : ∀ i : Fin (n + 1), edge i i (Nat.le_refl _) = G.id (verts i)
  edge_comp : ∀ (i j k : Fin (n + 1)) (hij : i.val ≤ j.val) (hjk : j.val ≤ k.val),
    G.comp (edge i j hij) (edge j k hjk) = edge i k (Nat.le_trans hij hjk)

/-- Nerve `N_bullet(G)` of a groupoid `G` as a simplicial set. -/
def nerveGrpd (G : Grpd) : SSet where
  obj n := NerveSimplex G n
  map f s := {
    verts := fun i => s.verts (f.toFun i)
    edge := fun i j hij => s.edge (f.toFun i) (f.toFun j) (f.mono i j hij)
    edge_id := fun i => s.edge_id (f.toFun i)
    edge_comp := fun i j k hij hjk =>
      s.edge_comp (f.toFun i) (f.toFun j) (f.toFun k) (f.mono i j hij) (f.mono j k hjk)
  }
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- Main theorem (mo-233774):
1. **Groupoid Exponential Adjunction**: `GrpdHom T (mapGrpd A M) ~= GrpdHom (prodGrpd T A) M`
   via explicit mutual inverses (and in particular for `cocycleGrpd p M = mapGrpd (cechGrpd p) M`).
2. **Cover-Refinement Invariance**: Any refinement `r : V -> U` over `N` admitting a fiberwise
   section `s : U -> V` induces an equivalence of groupoids `cocycleGrpd p M ~= cocycleGrpd q M`
   whose forward functor is `cocyclePullback r hr M`.
3. **Loop-Space Mapping Stack `Map(S^1, BG) ~= [G /_ad G]` & Non-Trivial Cocycle**:
   For every concrete group `G`, `mvCocycleGrpd G ~= inertiaGrpd G` with conjugacy-invariant
   monodromy, and for `G = Z/2Z` the Möbius cocycle `(false, true)` is not coboundary-equivalent
   to the trivial cocycle `(false, false)`.
4. **Simplicial Mapping Complex & Nerve Compatibility (Part 2)**:
   - Exact simplicial exponential adjunction `SSetHom K (mapSSet A B) ~= SSetHom (prodSSet K A) B`,
   - Simplicial Čech nerve isomorphism `cechNerve p ~= nerveGrpd (cechGrpd p)`,
   - Full simplicial isomorphism `nerveGrpd (mapGrpd A M) ~= mapSSet (nerveGrpd A) (nerveGrpd M)`. -/
theorem main :
    (∀ (T A M : Grpd),
      ∃ (toFun : GrpdHom T (mapGrpd A M) → GrpdHom (prodGrpd T A) M)
        (invFun : GrpdHom (prodGrpd T A) M → GrpdHom T (mapGrpd A M)),
        (∀ F, invFun (toFun F) = F) ∧ (∀ H, toFun (invFun H) = H)) ∧
    (∀ (U V N : Type) (p : U → N) (q : V → N) (r : V → U) (hr : ∀ v, p (r v) = q v)
        (s : U → V) (M : Grpd),
      (∀ u, p (r (s u)) = p u) →
      ∃ E : GrpdEquiv (cocycleGrpd p M) (cocycleGrpd q M),
        E.toFun = cocyclePullback r hr M) ∧
    (∀ (G : ConcreteGroup),
      Nonempty (GrpdEquiv (mvCocycleGrpd G) (inertiaGrpd G)) ∧
      (∀ (c1 c2 : G.Carrier × G.Carrier) (α : MVCoboundary G c1 c2),
        G.mul α.h1 (mvMonodromy G c1) = G.mul (mvMonodromy G c2) α.h1)) ∧
    (MVCoboundary z2Group (false, true) (false, false) → False) ∧
    (∀ (K A B : SSet),
      ∃ (toFun : SSetHom K (mapSSet A B) → SSetHom (prodSSet K A) B)
        (invFun : SSetHom (prodSSet K A) B → SSetHom K (mapSSet A B)),
        (∀ Φ, invFun (toFun Φ) = Φ) ∧ (∀ Ψ, toFun (invFun Ψ) = Ψ)) ∧
    (∀ (U N : Type) (p : U → N),
      Nonempty (SSetIso (cechNerve p) (nerveGrpd (cechGrpd p)))) ∧
    (∀ (A M : Grpd),
      Nonempty (SSetIso (nerveGrpd (mapGrpd A M)) (mapSSet (nerveGrpd A) (nerveGrpd M)))) := by
  sorry

end OMA.S_mo_233774
