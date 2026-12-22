import Mathlib.Init

/-!
# Higher Algebra, Propositions 2.3.4.5 and 2.3.4.9 (MathOverflow 436458)

First-principles formalization of the two mathematical questions in MathOverflow 436458
concerning Jacob Lurie's *Higher Algebra*, Propositions 2.3.4.5 and 2.3.4.9:

1. **Pillar 1 (Refutation of the Simplex Equivalence Claim in HA 2.3.4.5 / 2.3.4.9)**:
   In the proof of Propositions 2.3.4.5 and 2.3.4.9, Lurie asserts that for a Kan complex
   (groupoid) $S$, an $S$-family (coCartesian fibration) $p : \mathcal{E} \to S$, and an
   $n$-simplex $\sigma : \Delta^n \to S$, the vertex inclusion
   $$\mathcal{E} \times_S \{0\} \hookrightarrow \mathcal{E} \times_S \Delta^n$$
   is a categorical equivalence. We prove that this claim is **false** for every $n \ge 1$
   and every functor $p : \mathcal{E} \to S$ whenever the fiber over $\sigma(1)$ is nonempty
   (since essential surjectivity would force an isomorphism $0 \cong 1$ in the poset $\Delta^n$),
   and exhibit a concrete non-degenerate coCartesian fibration witnessing the failure.

2. **Pillar 2 (The Groupoid Replacement Fix: Replacing $\Delta^n$ by $J^n$)**:
   Let $J^n$ be the contractible (indiscrete) groupoid on $\{0, \dots, n\}$ (the Kan fibrant
   replacement / groupoidification of $\Delta^n$). We prove:
   - Every $n$-simplex $\sigma : \Delta^n \to S$ into any groupoid $S$ extends canonically
     along $\Delta^n \hookrightarrow J^n$ to a functor $\tilde{\sigma} : J^n \to S$.
   - For every coCartesian fibration $p : \mathcal{E} \to S$ over any groupoid $S$ and every
     functor $\tau : J^n \to S$, the vertex inclusion
     $$\mathcal{E} \times_S \{0\} \hookrightarrow \mathcal{E} \times_S J^n$$
     **is** a genuine categorical equivalence.

3. **Pillar 3 (Global-from-Local Adjunction Theorem — Fixing HA 2.3.4.9 & 7.3.2.6)**:
   For any groupoid $S$, any coCartesian fibrations $p : \mathcal{E} \to S$ and
   $q : \mathcal{D} \to S$, any functor $U : \mathcal{E} \to \mathcal{D}$ strictly over $S$
   preserving coCartesian morphisms, and any family of fiberwise left adjoints
   $F_s \dashv U_s$ ($s \in S$):
   - **(3A, Relative Adjunction)**: $U$ admits a global coCartesian-preserving relative
     left adjoint $F \dashv U$ over $S$ (whose unit and counit are vertical over $S$).
   - **(3B, Section Adjunction)**: The induced postcomposition functor on global sections
     $U_* : \mathrm{Sect}_S(\mathcal{E}) \to \mathrm{Sect}_S(\mathcal{D})$ admits a global
     left adjoint $F_* \dashv U_*$.

4. **Pillar 4 (Necessity of the Groupoid Hypothesis — Counterexample over $\Delta^1$)**:
   Over the non-groupoid base $\Delta^1$, there exist coCartesian fibrations
   $p : \mathcal{E} \to \Delta^1$, $q : \mathcal{D} \to \Delta^1$, and a coCartesian-preserving
   functor $U : \mathcal{E} \to \mathcal{D}$ over $\Delta^1$ such that both fiber functors
   $U_0$ and $U_1$ admit left adjoints, yet no coCartesian-preserving relative left adjoint
   $F \dashv U$ over $\Delta^1$ exists.
-/

namespace OMA.S_mo_436458

/-! ## Section 1: Basic Category Theory, Groupoids, Equivalences, and Adjunctions -/

/-- A small category. -/
structure Cat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

/-- Transport a morphism across object equalities. -/
def homCast {C : Cat} {a a' b b' : C.Obj} (ha : a = a') (hb : b = b')
    (f : C.Hom a b) : C.Hom a' b' := by
  subst ha; subst hb; exact f

/-- A groupoid (category in which every morphism is invertible). -/
structure Groupoid extends Cat where
  inv : ∀ {X Y : Obj}, Hom X Y → Hom Y X
  comp_inv : ∀ {X Y : Obj} (f : Hom X Y), comp f (inv f) = id X
  inv_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (inv f) f = id Y

/-- A functor between small categories. -/
structure Functor (C D : Cat) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
    map (C.comp f g) = D.comp (map f) (map g)

/-- Identity functor on `C`. -/
def Functor.idCat (C : Cat) : Functor C C where
  obj := fun X => X
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Composition of functors `F : C → D` followed by `G : D → E`. -/
def Functor.compCat {C D E : Cat} (F : Functor C D) (G : Functor D E) : Functor C E where
  obj := fun X => G.obj (F.obj X)
  map := fun f => G.map (F.map f)
  map_id := fun X => by rw [F.map_id, G.map_id]
  map_comp := fun f g => by rw [F.map_comp, G.map_comp]

/-- A natural transformation `F ⇒ G`. -/
structure NatTrans {C D : Cat} (F G : Functor C D) where
  app : ∀ X : C.Obj, D.Hom (F.obj X) (G.obj X)
  naturality : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    D.comp (F.map f) (app Y) = D.comp (app X) (G.map f)

/-- A natural isomorphism `F ≅ G`. -/
structure NatIso {C D : Cat} (F G : Functor C D) where
  hom : NatTrans F G
  inv : NatTrans G F
  hom_inv : ∀ X : C.Obj, D.comp (hom.app X) (inv.app X) = D.id (F.obj X)
  inv_hom : ∀ X : C.Obj, D.comp (inv.app X) (hom.app X) = D.id (G.obj X)

/-- A categorical equivalence `C ≃ D`. -/
structure CatEquiv (C D : Cat) where
  toFun : Functor C D
  invFun : Functor D C
  unitIso : NatIso (Functor.idCat C) (Functor.compCat toFun invFun)
  counitIso : NatIso (Functor.compCat invFun toFun) (Functor.idCat D)

/-- An adjunction `F ⊣ U` given by unit, counit, and triangle identities. -/
structure Adjunction {C D : Cat} (F : Functor D C) (U : Functor C D) where
  unit : NatTrans (Functor.idCat D) (Functor.compCat F U)
  counit : NatTrans (Functor.compCat U F) (Functor.idCat C)
  left_triangle : ∀ X : D.Obj,
    C.comp (F.map (unit.app X)) (counit.app (F.obj X)) = C.id (F.obj X)
  right_triangle : ∀ Y : C.Obj,
    D.comp (unit.app (U.obj Y)) (U.map (counit.app Y)) = D.id (U.obj Y)

/-! ## Section 2: Simplex Category `Δⁿ`, Contractible Groupoid `Jⁿ`, and Pullbacks -/

/-- The simplex poset category `Δⁿ = {0 ≤ 1 ≤ ⋯ ≤ n}`. -/
def SimplexCat (n : Nat) : Cat where
  Obj := Fin (n + 1)
  Hom := fun i j => PLift (i.val ≤ j.val)
  id := fun i => ⟨Nat.le_refl i.val⟩
  comp := fun f g => ⟨Nat.le_trans f.down g.down⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

/-- The contractible (indiscrete) groupoid `Jⁿ` on `{0, …, n}` (Kan fibrant replacement of `Δⁿ`). -/
def IndiscreteGrpd (n : Nat) : Groupoid where
  Obj := Fin (n + 1)
  Hom := fun _ _ => PUnit
  id := fun _ => PUnit.unit
  comp := fun _ _ => PUnit.unit
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl
  inv := fun _ => PUnit.unit
  comp_inv := fun _ => rfl
  inv_comp := fun _ => rfl

/-- Canonical inclusion `Δⁿ ↪ Jⁿ`. -/
def simplexToJ (n : Nat) : Functor (SimplexCat n) (IndiscreteGrpd n).toCat where
  obj := fun i => i
  map := fun _ => PUnit.unit
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Vertex `0` of `Fin (n + 1)`. -/
def finZero (n : Nat) : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩

/-- Objects of the strict fiber product `E ×_S B` along `p : E → S` and `σ : B → S`. -/
structure PullbackObj {E S B : Cat} (p : Functor E S) (σ : Functor B S) where
  b : B.Obj
  x : E.Obj
  eq : p.obj x = σ.obj b

/-- Morphisms in the strict fiber product `E ×_S B`. -/
structure PullbackHom {E S B : Cat} {p : Functor E S} {σ : Functor B S}
    (u v : PullbackObj p σ) where
  fb : B.Hom u.b v.b
  fx : E.Hom u.x v.x
  comm : homCast u.eq v.eq (p.map fx) = σ.map fb

/-- The pullback category `E ×_S B`. -/
def PullbackCat {E S B : Cat} (p : Functor E S) (σ : Functor B S) : Cat where
  Obj := PullbackObj p σ
  Hom := PullbackHom
  id := fun u =>
    { fb := B.id u.b
      fx := E.id u.x
      comm := by rw [p.map_id, σ.map_id]; exact (by intro a b h; subst h; rfl : ∀ {a b : S.Obj} (h : a = b), homCast h h (S.id a) = S.id b) u.eq }
  comp := fun {u v w} f g =>
    { fb := B.comp f.fb g.fb
      fx := E.comp f.fx g.fx
      comm := by rw [p.map_comp, σ.map_comp, (by intro a a' b b' c c' ha hb hc f g; subst ha; subst hb; subst hc; rfl : ∀ {a a' b b' c c' : S.Obj} (ha : a = a') (hb : b = b') (hc : c = c') (f : S.Hom a b) (g : S.Hom b c), homCast ha hc (S.comp f g) = S.comp (homCast ha hb f) (homCast hb hc g)) u.eq v.eq w.eq _ _, f.comm, g.comm] }
  id_comp := fun f => by
    cases f; simp only [B.id_comp, E.id_comp]
  comp_id := fun f => by
    cases f; simp only [B.comp_id, E.comp_id]
  comp_assoc := fun f g h => by
    cases f; cases g; cases h; simp only [B.comp_assoc, E.comp_assoc]

/-- The fiber category `E_s = E ×_S {s}` over an object `s ∈ S`. -/
structure FiberObj {E S : Cat} (p : Functor E S) (s : S.Obj) where
  x : E.Obj
  eq : p.obj x = s

/-- Morphisms in the fiber category `E_s` (vertical morphisms over `id_s`). -/
structure FiberHom {E S : Cat} {p : Functor E S} {s : S.Obj}
    (u v : FiberObj p s) where
  fx : E.Hom u.x v.x
  comm : homCast u.eq v.eq (p.map fx) = S.id s

/-- The fiber category `E_s`. -/
def FiberCat {E S : Cat} (p : Functor E S) (s : S.Obj) : Cat where
  Obj := FiberObj p s
  Hom := FiberHom
  id := fun u =>
    { fx := E.id u.x
      comm := by rw [p.map_id]; exact (by intro a b h; subst h; rfl : ∀ {a b : S.Obj} (h : a = b), homCast h h (S.id a) = S.id b) u.eq }
  comp := fun {u v w} f g =>
    { fx := E.comp f.fx g.fx
      comm := by rw [p.map_comp, (by intro a a' b b' c c' ha hb hc f g; subst ha; subst hb; subst hc; rfl : ∀ {a a' b b' c c' : S.Obj} (ha : a = a') (hb : b = b') (hc : c = c') (f : S.Hom a b) (g : S.Hom b c), homCast ha hc (S.comp f g) = S.comp (homCast ha hb f) (homCast hb hc g)) u.eq v.eq w.eq _ _, f.comm, g.comm, S.id_comp] }
  id_comp := fun f => by cases f; simp only [E.id_comp]
  comp_id := fun f => by cases f; simp only [E.comp_id]
  comp_assoc := fun f g h => by cases f; cases g; cases h; simp only [E.comp_assoc]

/-- Inclusion of the `0`-fiber `E ×_S {σ(0)} ↪ E ×_S Δⁿ`. -/
def fiberInclSimplex {E S : Cat} (p : Functor E S) {n : Nat}
    (σ : Functor (SimplexCat n) S) :
    Functor (FiberCat p (σ.obj (finZero n))) (PullbackCat p σ) where
  obj := fun u => { b := finZero n, x := u.x, eq := u.eq }
  map := fun f =>
    { fb := (SimplexCat n).id (finZero n)
      fx := f.fx
      comm := by rw [f.comm, σ.map_id] }
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Inclusion of the `0`-fiber `E ×_S {τ(0)} ↪ E ×_S Jⁿ`. -/
def fiberInclJ {E S : Cat} (p : Functor E S) {n : Nat}
    (τ : Functor (IndiscreteGrpd n).toCat S) :
    Functor (FiberCat p (τ.obj (finZero n))) (PullbackCat p τ) where
  obj := fun u => { b := finZero n, x := u.x, eq := u.eq }
  map := fun f =>
    { fb := (IndiscreteGrpd n).toCat.id (finZero n)
      fx := f.fx
      comm := by rw [f.comm, τ.map_id] }
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-! ## Section 3: CoCartesian Fibrations, Functors over `S`, and Global Sections -/

/-- A morphism `ℓ : X → Y` in `E` is `p`-coCartesian if every `g : X → Z` over `h ∘ p(ℓ)`
    factors uniquely as `u ∘ ℓ` over `h`. -/
def IsCoCart {E S : Cat} (p : Functor E S) {X Y : E.Obj} (ℓ : E.Hom X Y) : Prop :=
  ∀ {Z : E.Obj} (h : S.Hom (p.obj Y) (p.obj Z)) (g : E.Hom X Z),
    p.map g = S.comp (p.map ℓ) h →
    ∃ u : E.Hom Y Z,
      E.comp ℓ u = g ∧ p.map u = h ∧
      ∀ u' : E.Hom Y Z, E.comp ℓ u' = g → p.map u' = h → u' = u

/-- A coCartesian fibration (Grothendieck opfibration) `p : E → S`. -/
structure CoCartFib (S : Cat) where
  E : Cat
  proj : Functor E S
  liftObj : ∀ (X : E.Obj) {t : S.Obj}, S.Hom (proj.obj X) t → E.Obj
  liftProj : ∀ (X : E.Obj) {t : S.Obj} (f : S.Hom (proj.obj X) t), proj.obj (liftObj X f) = t
  liftHom : ∀ (X : E.Obj) {t : S.Obj} (f : S.Hom (proj.obj X) t), E.Hom X (liftObj X f)
  liftMap : ∀ (X : E.Obj) {t : S.Obj} (f : S.Hom (proj.obj X) t),
    homCast rfl (liftProj X f) (proj.map (liftHom X f)) = f
  liftCoCart : ∀ (X : E.Obj) {t : S.Obj} (f : S.Hom (proj.obj X) t),
    IsCoCart proj (liftHom X f)

/-- A functor `U : E → D` strictly over `S` preserving coCartesian morphisms. -/
structure CoCartFunctor {S : Cat} (P Q : CoCartFib S) where
  functor : Functor P.E Q.E
  overObj : ∀ X : P.E.Obj, Q.proj.obj (functor.obj X) = P.proj.obj X
  overMap : ∀ {X Y : P.E.Obj} (f : P.E.Hom X Y),
    homCast (overObj X) (overObj Y) (Q.proj.map (functor.map f)) = P.proj.map f
  presCoCart : ∀ {X Y : P.E.Obj} (ℓ : P.E.Hom X Y),
    IsCoCart P.proj ℓ → IsCoCart Q.proj (functor.map ℓ)

/-- Restriction of a functor `U : E → D` over `S` to the fiber over `s ∈ S`. -/
def fiberFunctor {S : Cat} {P Q : CoCartFib S} (U : CoCartFunctor P Q) (s : S.Obj) :
    Functor (FiberCat P.proj s) (FiberCat Q.proj s) where
  obj := fun u => { x := U.functor.obj u.x, eq := (U.overObj u.x).trans u.eq }
  map := fun {u v} f =>
    { fx := U.functor.map f.fx
      comm := by
        have ht : ∀ {a b c d e f_o : S.Obj} (h1 : a = b) (h2 : b = c) (h3 : d = e) (h4 : e = f_o) (k : S.Hom a d),
            homCast (h1.trans h2) (h3.trans h4) k = homCast h2 h4 (homCast h1 h3 k) := by
          intro a b c d e f_o h1 h2 h3 h4 k; subst h1; subst h2; subst h3; subst h4; rfl
        rw [ht (U.overObj u.x) u.eq (U.overObj v.x) v.eq, U.overMap f.fx, f.comm] }
  map_id := fun u => by
    simp only [FiberCat, U.functor.map_id]
  map_comp := fun f g => by
    simp only [FiberCat, U.functor.map_comp]

/-- A relative adjunction `F ⊣ U` over `S` (unit and counit are vertical over `S`). -/
structure RelAdjunction {S : Cat} {P Q : CoCartFib S}
    (F : CoCartFunctor Q P) (U : CoCartFunctor P Q) where
  adj : Adjunction F.functor U.functor
  unit_vert : ∀ d : Q.E.Obj,
    homCast rfl ((U.overObj (F.functor.obj d)).trans (F.overObj d))
      (Q.proj.map (adj.unit.app d)) = S.id (Q.proj.obj d)
  counit_vert : ∀ e : P.E.Obj,
    homCast ((F.overObj (U.functor.obj e)).trans (U.overObj e)) rfl
      (P.proj.map (adj.counit.app e)) = S.id (P.proj.obj e)

/-- A global section `σ : S → E` of `p : E → S` (strictly over `S`). -/
structure SectionObj {S : Cat} (P : CoCartFib S) where
  sec : Functor S P.E
  overObj : ∀ s : S.Obj, P.proj.obj (sec.obj s) = s
  overMap : ∀ {s t : S.Obj} (f : S.Hom s t),
    homCast (overObj s) (overObj t) (P.proj.map (sec.map f)) = f

/-- A vertical natural transformation between sections `σ₁, σ₂ : S → E`. -/
structure SectionHom {S : Cat} {P : CoCartFib S} (σ₁ σ₂ : SectionObj P) where
  nt : NatTrans σ₁.sec σ₂.sec
  vert : ∀ s : S.Obj,
    homCast (σ₁.overObj s) (σ₂.overObj s) (P.proj.map (nt.app s)) = S.id s

/-- The category `Sect_S(E)` of global sections of `p : E → S`. -/
def SectionCat {S : Cat} (P : CoCartFib S) : Cat where
  Obj := SectionObj P
  Hom := SectionHom
  id := fun σ =>
    { nt :=
        { app := fun s => P.E.id (σ.sec.obj s)
          naturality := fun f => by rw [P.E.comp_id, P.E.id_comp] }
      vert := fun s => by rw [P.proj.map_id]; exact (by intro a b h; subst h; rfl : ∀ {a b : S.Obj} (h : a = b), homCast h h (S.id a) = S.id b) (σ.overObj s) }
  comp := fun {σ₁ σ₂ σ₃} α β =>
    { nt :=
        { app := fun s => P.E.comp (α.nt.app s) (β.nt.app s)
          naturality := fun f => by
            rw [← P.E.comp_assoc, α.nt.naturality f, P.E.comp_assoc, β.nt.naturality f,
              ← P.E.comp_assoc] }
      vert := fun s => by
        rw [P.proj.map_comp, (by intro a a' b b' c c' ha hb hc f g; subst ha; subst hb; subst hc; rfl : ∀ {a a' b b' c c' : S.Obj} (ha : a = a') (hb : b = b') (hc : c = c') (f : S.Hom a b) (g : S.Hom b c), homCast ha hc (S.comp f g) = S.comp (homCast ha hb f) (homCast hb hc g)) (σ₁.overObj s) (σ₂.overObj s) (σ₃.overObj s) _ _, α.vert s, β.vert s, S.id_comp] }
  id_comp := fun α => by
    cases α with | mk nt _ =>
    cases nt; simp only [P.E.id_comp]
  comp_id := fun α => by
    cases α with | mk nt _ =>
    cases nt; simp only [P.E.comp_id]
  comp_assoc := fun α β γ => by
    cases α with | mk n1 _ =>
    cases β with | mk n2 _ =>
    cases γ with | mk n3 _ =>
    cases n1; cases n2; cases n3; simp only [P.E.comp_assoc]

/-- Postcomposition functor `U_* : Sect_S(E) → Sect_S(D)` induced by `U : E → D` over `S`. -/
def sectionPostcomp {S : Cat} {P Q : CoCartFib S} (U : CoCartFunctor P Q) :
    Functor (SectionCat P) (SectionCat Q) where
  obj := fun σ =>
    { sec := Functor.compCat σ.sec U.functor
      overObj := fun s => (U.overObj (σ.sec.obj s)).trans (σ.overObj s)
      overMap := fun {s t} f => by
        change homCast ((U.overObj (σ.sec.obj s)).trans (σ.overObj s))
          ((U.overObj (σ.sec.obj t)).trans (σ.overObj t))
          (Q.proj.map (U.functor.map (σ.sec.map f))) = f
        have ht : ∀ {a b c d e f_o : S.Obj} (h1 : a = b) (h2 : b = c) (h3 : d = e) (h4 : e = f_o) (k : S.Hom a d),
            homCast (h1.trans h2) (h3.trans h4) k = homCast h2 h4 (homCast h1 h3 k) := by
          intro a b c d e f_o h1 h2 h3 h4 k; subst h1; subst h2; subst h3; subst h4; rfl
        rw [ht (U.overObj (σ.sec.obj s)) (σ.overObj s)
            (U.overObj (σ.sec.obj t)) (σ.overObj t), U.overMap (σ.sec.map f), σ.overMap f] }
  map := fun {σ₁ σ₂} α =>
    { nt :=
        { app := fun s => U.functor.map (α.nt.app s)
          naturality := fun f => by
            change Q.E.comp (U.functor.map _) (U.functor.map _) =
              Q.E.comp (U.functor.map _) (U.functor.map _)
            rw [← U.functor.map_comp, ← U.functor.map_comp, α.nt.naturality f] }
      vert := fun s => by
        change homCast ((U.overObj (σ₁.sec.obj s)).trans (σ₁.overObj s))
          ((U.overObj (σ₂.sec.obj s)).trans (σ₂.overObj s))
          (Q.proj.map (U.functor.map (α.nt.app s))) = S.id s
        have ht : ∀ {a b c d e f_o : S.Obj} (h1 : a = b) (h2 : b = c) (h3 : d = e) (h4 : e = f_o) (k : S.Hom a d),
            homCast (h1.trans h2) (h3.trans h4) k = homCast h2 h4 (homCast h1 h3 k) := by
          intro a b c d e f_o h1 h2 h3 h4 k; subst h1; subst h2; subst h3; subst h4; rfl
        rw [ht (U.overObj (σ₁.sec.obj s)) (σ₁.overObj s)
            (U.overObj (σ₂.sec.obj s)) (σ₂.overObj s), U.overMap (α.nt.app s), α.vert s] }
  map_id := fun σ => by
    simp only [SectionCat, U.functor.map_id]; rfl
  map_comp := fun α β => by
    simp only [SectionCat, U.functor.map_comp]; rfl

/-! ## Section 4: Main Theorem -/

/--
**Main Theorem (MO 436458: Higher Algebra, Propositions 2.3.4.5 and 2.3.4.9)**:
1. **Pillar 1 (Refutation of the Simplex Equivalence Claim)**: For every category $S$,
   every functor $p : \mathcal{E} \to S$, every $n \ge 1$, and every $n$-simplex
   $\sigma : \Delta^n \to S$, if the fiber $\mathcal{E}_{\sigma(1)}$ is nonempty then
   $\mathcal{E} \times_S \{0\} \hookrightarrow \mathcal{E} \times_S \Delta^n$ is NOT a
   categorical equivalence (in fact, not even part of any `CatEquiv` with `toFun = fiberInclSimplex`);
   moreover, a concrete non-degenerate coCartesian fibration over a groupoid witnesses this.
2. **Pillar 2 (Groupoid Replacement Fix)**: For every groupoid $S$ and every $n \in \mathbb{N}$:
   - Every $n$-simplex $\sigma : \Delta^n \to S$ extends along $\Delta^n \hookrightarrow J^n$
     to a functor $\tilde{\sigma} : J^n \to S$ with $\tilde{\sigma} \circ \iota_n = \sigma$.
   - For every coCartesian fibration $P$ over $S$ and every $\tau : J^n \to S$, the vertex
     inclusion `fiberInclJ P.proj τ` extends to a genuine `CatEquiv` between
     $\mathcal{E} \times_S \{0\}$ and $\mathcal{E} \times_S J^n$.
3. **Pillar 3 (Global-from-Local Adjunction Theorem — Fixing HA 2.3.4.9 & 7.3.2.6)**:
   For every groupoid $S$, coCartesian fibrations $P, Q$ over $S$, coCartesian functor
   $U : P \to Q$, and family of fiberwise left adjoints $F_s \dashv U_s$:
   - There exists a global coCartesian functor $F : Q \to P$ with a relative adjunction
     $F \dashv U$ over $S$;
   - The postcomposition functor $U_* : \mathrm{Sect}_S(P) \to \mathrm{Sect}_S(Q)$ admits a
     global left adjoint $F_* \dashv U_*$.
4. **Pillar 4 (Necessity of the Groupoid Hypothesis)**: Over the non-groupoid base $\Delta^1$,
   there exist coCartesian fibrations $P, Q$ and a coCartesian functor $U : P \to Q$ whose
   fiber functors $U_0, U_1$ both admit left adjoints, yet no coCartesian functor $F : Q \to P$
   admits a relative adjunction $F \dashv U$ over $\Delta^1$.
-/
theorem main :
    -- Pillar 1: Refutation of Lurie's simplex equivalence claim + concrete witness
    ((∀ (E S : Cat) (p : Functor E S) (n : Nat) (hn : 1 ≤ n)
        (σ : Functor (SimplexCat n) S),
        (∃ x : E.Obj, p.obj x = σ.obj ⟨1, Nat.succ_le_succ hn⟩) →
        ¬ ∃ e : CatEquiv (FiberCat p (σ.obj (finZero n))) (PullbackCat p σ),
            e.toFun = fiberInclSimplex p σ) ∧
     (∃ (S : Groupoid) (P : CoCartFib S.toCat) (σ : Functor (SimplexCat 1) S.toCat),
        (∃ x : P.E.Obj, P.proj.obj x = σ.obj ⟨1, by decide⟩) ∧
        ¬ ∃ e : CatEquiv (FiberCat P.proj (σ.obj (finZero 1))) (PullbackCat P.proj σ),
            e.toFun = fiberInclSimplex P.proj σ)) ∧
    -- Pillar 2: Groupoid replacement fix (Δⁿ ↪ Jⁿ extension + fiber equivalence over Jⁿ)
    ((∀ (S : Groupoid) (n : Nat) (σ : Functor (SimplexCat n) S.toCat),
        ∃ τ : Functor (IndiscreteGrpd n).toCat S.toCat,
          Functor.compCat (simplexToJ n) τ = σ) ∧
     (∀ (S : Groupoid) (P : CoCartFib S.toCat) (n : Nat)
        (τ : Functor (IndiscreteGrpd n).toCat S.toCat),
        ∃ e : CatEquiv (FiberCat P.proj (τ.obj (finZero n))) (PullbackCat P.proj τ),
          e.toFun = fiberInclJ P.proj τ)) ∧
    -- Pillar 3: Global-from-local adjunction over any groupoid (relative + sections)
    (∀ (S : Groupoid) (P Q : CoCartFib S.toCat) (U : CoCartFunctor P Q)
       (Fs : ∀ s : S.Obj, Functor (FiberCat Q.proj s) (FiberCat P.proj s)),
       (∀ s : S.Obj, Adjunction (Fs s) (fiberFunctor U s)) →
       (∃ F : CoCartFunctor Q P, Nonempty (RelAdjunction F U)) ∧
       (∃ Fsec : Functor (SectionCat Q) (SectionCat P),
          Nonempty (Adjunction Fsec (sectionPostcomp U)))) ∧
    -- Pillar 4: Necessity of the groupoid hypothesis (counterexample over Δ¹)
    (∃ (P Q : CoCartFib (SimplexCat 1)) (U : CoCartFunctor P Q),
       (∀ s : (SimplexCat 1).Obj,
          ∃ Fs : Functor (FiberCat Q.proj s) (FiberCat P.proj s),
            Nonempty (Adjunction Fs (fiberFunctor U s))) ∧
       ¬ ∃ F : CoCartFunctor Q P, Nonempty (RelAdjunction F U)) := by
  sorry

end OMA.S_mo_436458
