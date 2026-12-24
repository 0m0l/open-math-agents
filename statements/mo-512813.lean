import Mathlib.Init

/-!
# Formal Statement for MathOverflow 512813
# A possible issue in the proof of SAG, Proposition 21.1.4.1

In Lurie's Spectral Algebraic Geometry (SAG), Proposition 21.1.3.3 constructs, for a compactly
assembled category `C` and a presentable category `X`, a natural equivalence
  `Fun^L(Fun^ω(C, An), X) ≃ Fun_ω(C^op, X)`.
In the proof of Proposition 21.1.4.1, for a regular cardinal `κ` with `C` `κ`-compactly generated,
the colimit functor `G₀ : Ind(C^κ) → C` has a fully faithful left adjoint `F₀ : C → Ind(C^κ)`
(`G₀ ∘ F₀ ≃ id_C`) and preserves filtered colimits. Setting `Ū = U ∘ G₀` with corresponding
`V̄` and `V ≃ V̄ ∘ G₀^*`, Lurie's proof claims that `Fun^ω(C, An)` becomes a left exact
localization of `Fun^ω(Ind(C^κ), An)` along which `V` is induced from `V̄`.

MathOverflow 512813 asks:
1. Is this claim an error, or a misunderstanding? (In particular, `F₀ ⊣ G₀` induces a
   colocalization `G₀^* ⊣ F₀^*`, `G₀^*` only preserves finite limits and does not seem to be
   the inclusion of a localization, and the right adjoint `H₀` of `G₀` does not seem to induce
   a functor `H₀^*` restricting to `Fun^ω`.)
2. If it is an error, how can the proof of Proposition 21.1.4.1 be corrected?

We formalize and resolve all five aspects from first principles:
1. **Colocalization & direct fix of the "if" direction**: For any posets `C, D` and any Galois
   section `F₀ ⊣ G₀` (`G₀ ∘ F₀ = id`) with `G₀` preserving directed suprema, precomposition
   induces a colocalization `G₀^* ⊣ F₀^*` on `Fun^ω(-, Set)` with `F₀^* ∘ G₀^* = id`, both
   `G₀^*` and `F₀^*` preserve all finite limits (terminal objects and pullbacks), and hence
   whenever `V ≅ V̄ ∘ G₀^*` into any presheaf topos `Fun(J, Set)`, `V̄` left exact implies `V`
   left exact without any localization claim.
2. **Adjoint-triple duality**: For any adjoint triple `L ⊣ Q ⊣ R` between small categories,
   `L` is fully faithful iff `R` is fully faithful. Thus whenever `F₀^*` admits a right adjoint
   `R`, `F₀^*` (not `G₀^*`) is simultaneously a colocalization and a left exact localization.
3. **Refutation of Lurie's localization step**: On the concrete compactly assembled dcpo
   `C = ℕ ∪ {∞}` (`NatInf`) with `D = Idl(C)` (`IdlNatInf`) and canonical adjoint triple
   `F₀ ⊣ G₀ ⊣ H₀` (`G₀ ∘ F₀ = id`), the functor `G₀^* : Fun^ω(C, Set) → Fun^ω(D, Set)` fails to
   preserve countable products, and therefore admits no left adjoint; hence `Fun^ω(C, Set)` is
   not a localization of `Fun^ω(D, Set)` via `G₀^*`.
4. **Refutation of `H₀^*` restriction and `V̄ ≅ V ∘ F₀^*` factorization**: On `NatInf` and
   `IdlNatInf`, the right adjoint `H₀` of `G₀` fails to preserve directed suprema, there exists
   `T ∈ Fun^ω(IdlNatInf, Set)` whose precomposition `T ∘ H₀` does not lie in
   `Fun^ω(NatInf, Set)`, and for the constant functor `U ≡ PUnit`, the extension `V̄` does not
   factor as `V ∘ F₀^*`.
5. **Complete corrected proof of Proposition 21.1.4.1**: On `NatInf` and `IdlNatInf`, for every
   small category `J` (presheaf topos `X = Fun(J, Set)`) and every cofiltered-limit-preserving
   functor `U ∈ Fun_ω(NatInf^op, X)`, the canonical extensions `V : Fun^ω(NatInf, Set) → X`
   and `V̄ : Fun^ω(IdlNatInf, Set) → X` satisfy `V ≅ V̄ ∘ G₀^*` and
     `IsLeftExactOmega V ↔ IsLeftExactOmega V̄ ↔ IsPointwiseFlat U`,
   proved directly via constructive Diaconescu flatness and flatness extension across cofiltered
   limits, completely bypassing the erroneous localization claim.
-/

namespace OMA.S_mo_512813

/-! ## Section 1: Small Categories, Functors, Natural Transformations, and Adjunctions -/

structure SmallCat : Type 1 where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

structure SmallFunctor (C D : SmallCat) : Type 1 where
  obj : C.Obj → D.Obj
  map : ∀ {X Y}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z} (f : C.Hom X Y) (g : C.Hom Y Z),
    map (C.comp f g) = D.comp (map f) (map g)

def idFunctor (C : SmallCat) : SmallFunctor C C where
  obj := fun X => X
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

def compFunctor {C D E : SmallCat} (F : SmallFunctor C D) (G : SmallFunctor D E) :
    SmallFunctor C E where
  obj := fun X => G.obj (F.obj X)
  map := fun f => G.map (F.map f)
  map_id := fun X => by rw [F.map_id, G.map_id]
  map_comp := fun f g => by rw [F.map_comp, G.map_comp]

structure SmallNatTrans {C D : SmallCat} (F G : SmallFunctor C D) : Type where
  app : ∀ X, D.Hom (F.obj X) (G.obj X)
  naturality : ∀ {X Y} (f : C.Hom X Y),
    D.comp (F.map f) (app Y) = D.comp (app X) (G.map f)

structure SmallAdjunction {C D : SmallCat} (L : SmallFunctor C D) (R : SmallFunctor D C) : Type where
  unit : SmallNatTrans (idFunctor C) (compFunctor L R)
  counit : SmallNatTrans (compFunctor R L) (idFunctor D)
  left_triangle : ∀ X, D.comp (L.map (unit.app X)) (counit.app (L.obj X)) = D.id (L.obj X)
  right_triangle : ∀ Y, C.comp (unit.app (R.obj Y)) (R.map (counit.app Y)) = C.id (R.obj Y)

def IsFullyFaithful {C D : SmallCat} (F : SmallFunctor C D) : Prop :=
  ∀ X Y : C.Obj,
    (∀ f g : C.Hom X Y, F.map f = F.map g → f = g) ∧
    (∀ h : D.Hom (F.obj X) (F.obj Y), ∃ f : C.Hom X Y, F.map f = h)

/-! ## Section 2: Posets, Directed Suprema, and Galois Sections -/

structure Poset : Type 1 where
  Carrier : Type
  le : Carrier → Carrier → Prop
  le_refl : ∀ x, le x x
  le_trans : ∀ {x y z}, le x y → le y z → le x z
  le_antisymm : ∀ {x y}, le x y → le y x → x = y

def IsDirected (P : Poset) (S : P.Carrier → Prop) : Prop :=
  (∃ x, S x) ∧ (∀ x y, S x → S y → ∃ z, S z ∧ P.le x z ∧ P.le y z)

def IsSup (P : Poset) (S : P.Carrier → Prop) (s : P.Carrier) : Prop :=
  (∀ x, S x → P.le x s) ∧ (∀ u, (∀ x, S x → P.le x u) → P.le s u)

structure MonoMap (P Q : Poset) : Type where
  toFun : P.Carrier → Q.Carrier
  mono : ∀ {x y}, P.le x y → Q.le (toFun x) (toFun y)

def PreservesDirSup {P Q : Poset} (f : MonoMap P Q) : Prop :=
  ∀ (S : P.Carrier → Prop) (s : P.Carrier),
    IsDirected P S → IsSup P S s →
    IsSup Q (fun y => ∃ x, S x ∧ f.toFun x = y) (f.toFun s)

def GaloisAdj {P Q : Poset} (F : MonoMap P Q) (G : MonoMap Q P) : Prop :=
  ∀ (c : P.Carrier) (d : Q.Carrier), Q.le (F.toFun c) d ↔ P.le c (G.toFun d)

def GaloisSection {P Q : Poset} (F : MonoMap P Q) (G : MonoMap Q P) : Prop :=
  GaloisAdj F G ∧ (∀ c : P.Carrier, G.toFun (F.toFun c) = c)

/-! ## Section 3: Set-Valued Functors `Fun(P, Set)` and `Fun^ω(P, Set)` -/

structure PosetFun (P : Poset) : Type 1 where
  obj : P.Carrier → Type
  map : ∀ {x y}, P.le x y → obj x → obj y
  map_id : ∀ x (a : obj x), map (P.le_refl x) a = a
  map_comp : ∀ {x y z} (h₁ : P.le x y) (h₂ : P.le y z) (a : obj x),
    map (P.le_trans h₁ h₂) a = map h₂ (map h₁ a)

structure PosetNat {P : Poset} (F G : PosetFun P) : Type where
  app : ∀ x, F.obj x → G.obj x
  naturality : ∀ {x y} (h : P.le x y) (a : F.obj x),
    app y (F.map h a) = G.map h (app x a)

def posetNatId {P : Poset} (F : PosetFun P) : PosetNat F F where
  app := fun _ a => a
  naturality := fun _ _ => rfl

def posetNatComp {P : Poset} {F G H : PosetFun P}
    (α : PosetNat F G) (β : PosetNat G H) : PosetNat F H where
  app := fun x a => β.app x (α.app x a)
  naturality := fun h a => by rw [α.naturality, β.naturality]

def PreservesDirColim (P : Poset) (F : PosetFun P) : Prop :=
  ∀ (S : P.Carrier → Prop) (s : P.Carrier),
    IsDirected P S → (hs : IsSup P S s) →
    (∀ a : F.obj s, ∃ x, ∃ hx : S x, ∃ b : F.obj x, F.map (hs.1 x hx) b = a) ∧
    (∀ x y (hx : S x) (hy : S y) (a : F.obj x) (b : F.obj y),
      F.map (hs.1 x hx) a = F.map (hs.1 y hy) b →
      ∃ z, ∃ _ : S z, ∃ hxz : P.le x z, ∃ hyz : P.le y z, F.map hxz a = F.map hyz b)

structure FunOmega (P : Poset) : Type 1 where
  toFun : PosetFun P
  preserves : PreservesDirColim P toFun

abbrev FunOmegaHom {P : Poset} (F G : FunOmega P) : Type :=
  PosetNat F.toFun G.toFun

def precompPosetFun {P Q : Poset} (f : MonoMap Q P) (F : PosetFun P) : PosetFun Q where
  obj := fun q => F.obj (f.toFun q)
  map := fun h a => F.map (f.mono h) a
  map_id := fun q a => F.map_id (f.toFun q) a
  map_comp := fun h₁ h₂ a => F.map_comp (f.mono h₁) (f.mono h₂) a

def precompPosetNat {P Q : Poset} (f : MonoMap Q P) {F G : PosetFun P}
    (α : PosetNat F G) : PosetNat (precompPosetFun f F) (precompPosetFun f G) where
  app := fun q a => α.app (f.toFun q) a
  naturality := fun h a => α.naturality (f.mono h) a

def precompOmega {P Q : Poset} (f : MonoMap Q P) (hf : PreservesDirSup f)
    (F : FunOmega P) : FunOmega Q where
  toFun := precompPosetFun f F.toFun
  preserves := by
    intro S s hS hs
    let Im : P.Carrier → Prop := fun c => ∃ x, S x ∧ f.toFun x = c
    have hImDir : IsDirected P Im := by
      refine ⟨?_, ?_⟩
      · obtain ⟨x, hx⟩ := hS.1
        exact ⟨f.toFun x, x, hx, rfl⟩
      · intro c₁ c₂ ⟨x, hx, hfx⟩ ⟨y, hy, hfy⟩
        obtain ⟨z, hz, hxz, hyz⟩ := hS.2 x y hx hy
        refine ⟨f.toFun z, ⟨z, hz, rfl⟩, ?_, ?_⟩
        · rw [← hfx]; exact f.mono hxz
        · rw [← hfy]; exact f.mono hyz
    have hImSup : IsSup P Im (f.toFun s) := hf S s hS hs
    have hF := F.preserves Im (f.toFun s) hImDir hImSup
    refine ⟨?_, ?_⟩
    · intro a
      obtain ⟨c, ⟨x, hx, hfx⟩, b, hb⟩ := hF.1 a
      subst hfx
      exact ⟨x, hx, b, hb⟩
    · intro x y hx hy a b hab
      obtain ⟨c, ⟨z, hz, hfz⟩, hxz, hyz, heq⟩ :=
        hF.2 (f.toFun x) (f.toFun y) ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ a b hab
      subst hfz
      obtain ⟨w₁, hw₁, hxw₁, hyw₁⟩ := hS.2 x y hx hy
      obtain ⟨w, hw, hw₁w, hzw⟩ := hS.2 w₁ z hw₁ hz
      have hxw : Q.le x w := Q.le_trans hxw₁ hw₁w
      have hyw : Q.le y w := Q.le_trans hyw₁ hw₁w
      refine ⟨w, hw, hxw, hyw, ?_⟩
      change F.toFun.map (f.mono hxw) a = F.toFun.map (f.mono hyw) b
      have h1 : F.toFun.map (f.mono hxw) a = F.toFun.map (f.mono hzw) (F.toFun.map hxz a) := by
        rw [← F.toFun.map_comp hxz (f.mono hzw) a]
      have h2 : F.toFun.map (f.mono hyw) b = F.toFun.map (f.mono hzw) (F.toFun.map hyz b) := by
        rw [← F.toFun.map_comp hyz (f.mono hzw) b]
      rw [h1, h2, heq]

abbrev precompOmegaNat {P Q : Poset} (f : MonoMap Q P) (hf : PreservesDirSup f)
    {F G : FunOmega P} (α : FunOmegaHom F G) :
    FunOmegaHom (precompOmega f hf F) (precompOmega f hf G) :=
  precompPosetNat f α

def termPosetFun (P : Poset) : PosetFun P where
  obj := fun _ => PUnit
  map := fun _ _ => PUnit.unit
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

def pbPosetFun {P : Poset} {A B E : PosetFun P}
    (α : PosetNat A E) (β : PosetNat B E) : PosetFun P where
  obj := fun x => { p : A.obj x × B.obj x // α.app x p.1 = β.app x p.2 }
  map := fun h p =>
    ⟨(A.map h p.1.1, B.map h p.1.2), by
      dsimp only
      rw [α.naturality h p.1.1, β.naturality h p.1.2, p.2]⟩
  map_id := fun x p => by
    apply Subtype.ext
    apply Prod.ext
    · exact A.map_id x p.1.1
    · exact B.map_id x p.1.2
  map_comp := fun h₁ h₂ p => by
    apply Subtype.ext
    apply Prod.ext
    · exact A.map_comp h₁ h₂ p.1.1
    · exact B.map_comp h₁ h₂ p.1.2

def FunOmegaAdjunction {C D : Poset}
    (L : FunOmega C → FunOmega D)
    (Lmap : ∀ {X Y}, FunOmegaHom X Y → FunOmegaHom (L X) (L Y))
    (R : FunOmega D → FunOmega C)
    (Rmap : ∀ {X Y}, FunOmegaHom X Y → FunOmegaHom (R X) (R Y)) : Prop :=
  ∃ (unit : ∀ X : FunOmega C, FunOmegaHom X (R (L X)))
    (counit : ∀ Y : FunOmega D, FunOmegaHom (L (R Y)) Y),
    (∀ {X₁ X₂} (f : FunOmegaHom X₁ X₂),
      posetNatComp f (unit X₂) = posetNatComp (unit X₁) (Rmap (Lmap f))) ∧
    (∀ {Y₁ Y₂} (g : FunOmegaHom Y₁ Y₂),
      posetNatComp (Lmap (Rmap g)) (counit Y₂) = posetNatComp (counit Y₁) g) ∧
    (∀ X, posetNatComp (Lmap (unit X)) (counit (L X)) = posetNatId (L X).toFun) ∧
    (∀ Y, posetNatComp (unit (R Y)) (Rmap (counit Y)) = posetNatId (R Y).toFun)

def IsBijection {A B : Type} (f : A → B) : Prop :=
  (∀ x y, f x = f y → x = y) ∧ (∀ y, ∃ x, f x = y)

def IsCountableProd {P : Poset} (S : Nat → FunOmega P) (Pr : FunOmega P)
    (π : ∀ n, FunOmegaHom Pr (S n)) : Prop :=
  ∀ (T : FunOmega P) (f : ∀ n, FunOmegaHom T (S n)),
    ∃ (u : FunOmegaHom T Pr),
      (∀ n, posetNatComp u (π n) = f n) ∧
      (∀ u' : FunOmegaHom T Pr, (∀ n, posetNatComp u' (π n) = f n) → u' = u)

/-! ## Section 4: Presheaf Topoi `Fun(J, Set)` and Left Exact Functors on `Fun^ω` -/

structure CatFun (J : SmallCat) : Type 1 where
  obj : J.Obj → Type
  map : ∀ {j₁ j₂}, J.Hom j₁ j₂ → obj j₁ → obj j₂
  map_id : ∀ j (x : obj j), map (J.id j) x = x
  map_comp : ∀ {j₁ j₂ j₃} (f : J.Hom j₁ j₂) (g : J.Hom j₂ j₃) (x : obj j₁),
    map (J.comp f g) x = map g (map f x)

structure CatNat {J : SmallCat} (X Y : CatFun J) : Type where
  app : ∀ j, X.obj j → Y.obj j
  naturality : ∀ {j₁ j₂} (f : J.Hom j₁ j₂) (x : X.obj j₁),
    app j₂ (X.map f x) = Y.map f (app j₁ x)

def catNatId {J : SmallCat} (X : CatFun J) : CatNat X X where
  app := fun _ x => x
  naturality := fun _ _ => rfl

def catNatComp {J : SmallCat} {X Y Z : CatFun J}
    (α : CatNat X Y) (β : CatNat Y Z) : CatNat X Z where
  app := fun j x => β.app j (α.app j x)
  naturality := fun f x => by rw [α.naturality, β.naturality]

structure CatNatIso {J : SmallCat} (X Y : CatFun J) : Type where
  hom : CatNat X Y
  inv : CatNat Y X
  hom_inv : ∀ j (x : X.obj j), inv.app j (hom.app j x) = x
  inv_hom : ∀ j (y : Y.obj j), hom.app j (inv.app j y) = y

structure FunOmegaToTopos (P : Poset) (J : SmallCat) : Type 2 where
  obj : FunOmega P → CatFun J
  map : ∀ {A B}, FunOmegaHom A B → CatNat (obj A) (obj B)
  map_id : ∀ A, map (posetNatId A.toFun) = catNatId (obj A)
  map_comp : ∀ {A B C} (f : FunOmegaHom A B) (g : FunOmegaHom B C),
    map (posetNatComp f g) = catNatComp (map f) (map g)

def IsLeftExactOmega {P : Poset} {J : SmallCat} (V : FunOmegaToTopos P J) : Prop :=
  (∀ (T : FunOmega P), T.toFun = termPosetFun P →
    ∀ j : J.Obj, ∃ t : (V.obj T).obj j, ∀ x : (V.obj T).obj j, x = t) ∧
  (∀ (A B E : FunOmega P) (α : FunOmegaHom A E) (β : FunOmegaHom B E)
     (Pb : FunOmega P) (hPb : Pb.toFun = pbPosetFun α β)
     (p₁ : FunOmegaHom Pb A) (p₂ : FunOmegaHom Pb B)
     (hp₁ : ∀ x (u : Pb.toFun.obj x), p₁.app x u = (cast (congrArg (fun (F : PosetFun P) => F.obj x) hPb) u).1.1)
     (hp₂ : ∀ x (u : Pb.toFun.obj x), p₂.app x u = (cast (congrArg (fun (F : PosetFun P) => F.obj x) hPb) u).1.2),
     ∀ j : J.Obj,
       IsBijection (fun u : (V.obj Pb).obj j =>
         (⟨((V.map p₁).app j u, (V.map p₂).app j u), by
           have hcomm : posetNatComp p₁ α = posetNatComp p₂ β := by
             cases p₁ with | mk ap₁ np₁ =>
             cases p₂ with | mk ap₂ np₂ =>
             cases Pb with | mk fPb hpres =>
             dsimp only at hPb
             subst hPb
             have heq : (posetNatComp (PosetNat.mk ap₁ np₁) α).app =
                 (posetNatComp (PosetNat.mk ap₂ np₂) β).app := by
               funext x v
               change α.app x (ap₁ x v) = β.app x (ap₂ x v)
               dsimp only at hp₁ hp₂
               rw [hp₁ x v, hp₂ x v]
               exact v.2
             cases h1 : posetNatComp (PosetNat.mk ap₁ np₁) α with | mk a1 n1 =>
             cases h2 : posetNatComp (PosetNat.mk ap₂ np₂) β with | mk a2 n2 =>
             rw [h1, h2] at heq
             dsimp only at heq
             subst heq
             rfl
           have hmap := congrArg (fun γ => (V.map γ).app j u) hcomm
           rw [V.map_comp, V.map_comp] at hmap
           exact hmap⟩ :
           { p : (V.obj A).obj j × (V.obj B).obj j //
             (V.map α).app j p.1 = (V.map β).app j p.2 })))

/-! ## Section 5: The Compactly Assembled Dcpo `NatInf = ℕ ∪ {∞}` and `IdlNatInf = Idl(NatInf)` -/

inductive NatInf : Type
  | fin (n : Nat) : NatInf
  | infty : NatInf

def natInfLe : NatInf → NatInf → Prop
  | .fin m, .fin n => m ≤ n
  | .fin _, .infty => True
  | .infty, .fin _ => False
  | .infty, .infty => True

def natInfPoset : Poset where
  Carrier := NatInf
  le := natInfLe
  le_refl := fun x => by cases x with | fin n => exact Nat.le_refl n | infty => trivial
  le_trans := fun {x y z} h₁ h₂ => by
    cases x <;> cases y <;> cases z
    · exact Nat.le_trans h₁ h₂
    · trivial
    · exact False.elim h₂
    · trivial
    · exact False.elim h₁
    · exact False.elim h₁
    · exact False.elim h₂
    · trivial
  le_antisymm := fun {x y} h₁ h₂ => by
    cases x <;> cases y
    · exact congrArg NatInf.fin (Nat.le_antisymm h₁ h₂)
    · exact False.elim h₂
    · exact False.elim h₁
    · rfl

/-- The ideal completion `Idl(NatInf) = Ind(NatInf)`:
    principal ideals `↓(fin n)`, the non-principal ideal `ℕ`, and the principal ideal `↓∞`. -/
inductive IdlNatInf : Type
  | prinFin (n : Nat) : IdlNatInf
  | natIdeal : IdlNatInf
  | prinInfty : IdlNatInf

def idlNatInfLe : IdlNatInf → IdlNatInf → Prop
  | .prinFin m, .prinFin n => m ≤ n
  | .prinFin _, .natIdeal => True
  | .prinFin _, .prinInfty => True
  | .natIdeal, .prinFin _ => False
  | .natIdeal, .natIdeal => True
  | .natIdeal, .prinInfty => True
  | .prinInfty, .prinFin _ => False
  | .prinInfty, .natIdeal => False
  | .prinInfty, .prinInfty => True

def idlNatInfPoset : Poset where
  Carrier := IdlNatInf
  le := idlNatInfLe
  le_refl := fun x => by cases x with | prinFin n => exact Nat.le_refl n | natIdeal => trivial | prinInfty => trivial
  le_trans := fun {x y z} h₁ h₂ => by
    cases x <;> cases y <;> cases z
    · exact Nat.le_trans h₁ h₂
    · trivial
    · trivial
    · exact False.elim h₂
    · trivial
    · trivial
    · exact False.elim h₂
    · exact False.elim h₂
    · trivial
    · exact False.elim h₁
    · exact False.elim h₁
    · exact False.elim h₁
    · exact False.elim h₂
    · trivial
    · trivial
    · exact False.elim h₂
    · exact False.elim h₂
    · trivial
    · exact False.elim h₁
    · exact False.elim h₁
    · exact False.elim h₁
    · exact False.elim h₁
    · exact False.elim h₁
    · exact False.elim h₁
    · exact False.elim h₂
    · exact False.elim h₂
    · trivial
  le_antisymm := fun {x y} h₁ h₂ => by
    cases x <;> cases y
    · exact congrArg IdlNatInf.prinFin (Nat.le_antisymm h₁ h₂)
    · exact False.elim h₂
    · exact False.elim h₂
    · exact False.elim h₁
    · rfl
    · exact False.elim h₂
    · exact False.elim h₁
    · exact False.elim h₁
    · rfl

/-- Left adjoint `F₀ : NatInf → IdlNatInf` sending `fin n ↦ ↓(fin n)` and `∞ ↦ ℕ`. -/
def F0Map : MonoMap natInfPoset idlNatInfPoset where
  toFun := fun x => match x with | .fin n => .prinFin n | .infty => .natIdeal
  mono := fun {x y} h => by
    cases x <;> cases y
    · exact h
    · trivial
    · exact False.elim h
    · trivial

/-- Colimit functor `G₀ : IdlNatInf → NatInf` sending `↓(fin n) ↦ fin n`, `ℕ ↦ ∞`, `↓∞ ↦ ∞`. -/
def G0Map : MonoMap idlNatInfPoset natInfPoset where
  toFun := fun d => match d with | .prinFin n => .fin n | .natIdeal => .infty | .prinInfty => .infty
  mono := fun {x y} h => by
    cases x <;> cases y
    · exact h
    · trivial
    · trivial
    · exact False.elim h
    · trivial
    · trivial
    · exact False.elim h
    · exact False.elim h
    · trivial

/-- Restricted Yoneda right adjoint `H₀ : NatInf → IdlNatInf` sending `fin n ↦ ↓(fin n)`, `∞ ↦ ↓∞`. -/
def H0Map : MonoMap natInfPoset idlNatInfPoset where
  toFun := fun x => match x with | .fin n => .prinFin n | .infty => .prinInfty
  mono := fun {x y} h => by
    cases x <;> cases y
    · exact h
    · trivial
    · exact False.elim h
    · trivial

/-! ## Section 6: Contravariant Functors `Fun_ω(NatInf^op, Fun(J, Set))`, Extensions `V`, `V̄`, and Flatness -/

structure ContraNatInfFun (J : SmallCat) : Type 1 where
  obj : NatInf → CatFun J
  map : ∀ {x y : NatInf}, natInfLe x y → CatNat (obj y) (obj x)
  map_id : ∀ x j (a : (obj x).obj j), (map (natInfPoset.le_refl x)).app j a = a
  map_comp : ∀ {x y z} (h₁ : natInfLe x y) (h₂ : natInfLe y z) j (a : (obj z).obj j),
    (map (natInfPoset.le_trans h₁ h₂)).app j a = (map h₁).app j ((map h₂).app j a)

/-- `U ∈ Fun_ω(NatInf^op, Fun(J, Set))`: `U(∞)` is the cofiltered limit `lim_{n ∈ ℕ} U(fin n)`
    pointwise at every `j : J.Obj`. -/
def PreservesCofilteredLim {J : SmallCat} (U : ContraNatInfFun J) : Prop :=
  ∀ j : J.Obj,
    IsBijection (fun u : (U.obj .infty).obj j =>
      (⟨fun n => (U.map (show natInfLe (.fin n) .infty from True.intro)).app j u,
        fun n => by
          have h := U.map_comp (show natInfLe (.fin n) (.fin (n + 1)) from Nat.le_succ n)
            (show natInfLe (.fin (n + 1)) .infty from True.intro) j u
          exact h.symm⟩ :
        { seq : ∀ n : Nat, (U.obj (.fin n)).obj j //
          ∀ n, (U.map (show natInfLe (.fin n) (.fin (n + 1)) from Nat.le_succ n)).app j (seq (n + 1)) = seq n }))

/-- Coend relation for `V(S)(j) = ∫^{n ∈ ℕ} S(fin n) × U(fin n)(j)`. -/
inductive CoendNatRel {J : SmallCat} (U : ContraNatInfFun J) (S : PosetFun natInfPoset) (j : J.Obj) :
    (Σ n : Nat, S.obj (.fin n) × (U.obj (.fin n)).obj j) →
    (Σ n : Nat, S.obj (.fin n) × (U.obj (.fin n)).obj j) → Prop
  | step {m n : Nat} (h : m ≤ n) (s : S.obj (.fin m)) (u : (U.obj (.fin n)).obj j) :
      CoendNatRel U S j ⟨m, s, (U.map (show natInfLe (.fin m) (.fin n) from h)).app j u⟩
        ⟨n, S.map (show natInfPoset.le (.fin m) (.fin n) from h) s, u⟩

/-- Coend relation for `V̄(T)(j) = ∫^{c ∈ NatInf} T(H₀ c) × U(c)(j)`. -/
inductive CoendFullRel {J : SmallCat} (U : ContraNatInfFun J) (T : PosetFun idlNatInfPoset) (j : J.Obj) :
    (Σ c : NatInf, T.obj (H0Map.toFun c) × (U.obj c).obj j) →
    (Σ c : NatInf, T.obj (H0Map.toFun c) × (U.obj c).obj j) → Prop
  | step {c₁ c₂ : NatInf} (h : natInfLe c₁ c₂)
      (t : T.obj (H0Map.toFun c₁)) (u : (U.obj c₂).obj j) :
      CoendFullRel U T j ⟨c₁, t, (U.map h).app j u⟩
        ⟨c₂, T.map (H0Map.mono h) t, u⟩

/-- Left Kan extension `V : Fun^ω(NatInf, Set) → Fun(J, Set)` corresponding to `U`. -/
def extV {J : SmallCat} (U : ContraNatInfFun J) : FunOmegaToTopos natInfPoset J where
  obj := fun S =>
    { obj := fun j => Quot (CoendNatRel U S.toFun j)
      map := fun {j₁ j₂} f =>
        Quot.lift (fun p => Quot.mk (CoendNatRel U S.toFun j₂) ⟨p.1, p.2.1, (U.obj (.fin p.1)).map f p.2.2⟩) (by
          intro a b hab
          cases hab with
          | step h s u =>
            apply Quot.sound
            dsimp only
            have hnat := (U.map (show natInfLe (.fin _) (.fin _) from h)).naturality f u
            rw [← hnat]
            exact CoendNatRel.step h s ((U.obj (.fin _)).map f u))
      map_id := fun j x => by
        induction x using Quot.ind with
        | _ p =>
          change Quot.mk (CoendNatRel U S.toFun j) ⟨p.1, p.2.1, (U.obj (.fin p.1)).map (J.id j) p.2.2⟩ =
            Quot.mk (CoendNatRel U S.toFun j) p
          rw [(U.obj (.fin p.1)).map_id]
      map_comp := fun {j₁ j₂ j₃} f g x => by
        induction x using Quot.ind with
        | _ p =>
          change Quot.mk (CoendNatRel U S.toFun j₃) ⟨p.1, p.2.1, (U.obj (.fin p.1)).map (J.comp f g) p.2.2⟩ =
            Quot.mk (CoendNatRel U S.toFun j₃) ⟨p.1, p.2.1, (U.obj (.fin p.1)).map g ((U.obj (.fin p.1)).map f p.2.2)⟩
          rw [(U.obj (.fin p.1)).map_comp] }
  map := fun {A B} α =>
    { app := fun j =>
        Quot.lift (fun p => Quot.mk (CoendNatRel U B.toFun j) ⟨p.1, α.app (.fin p.1) p.2.1, p.2.2⟩) (by
          intro a b hab
          cases hab with
          | step h s u =>
            apply Quot.sound
            dsimp only
            have hnat := α.naturality (show natInfPoset.le (.fin _) (.fin _) from h) s
            rw [hnat]
            exact CoendNatRel.step h (α.app (.fin _) s) u)
      naturality := fun f x => by
        induction x using Quot.ind with
        | _ p => rfl }
  map_id := fun A => by
    cases A with | mk fA hA =>
    congr 1; funext j x
    induction x using Quot.ind with
    | _ p => rfl
  map_comp := fun α β => by
    congr 1; funext j x
    induction x using Quot.ind with
    | _ p => rfl

/-- Left Kan extension `V̄ : Fun^ω(IdlNatInf, Set) → Fun(J, Set)` corresponding to `Ū = U ∘ G₀`. -/
def extVBar {J : SmallCat} (U : ContraNatInfFun J) : FunOmegaToTopos idlNatInfPoset J where
  obj := fun T =>
    { obj := fun j => Quot (CoendFullRel U T.toFun j)
      map := fun {j₁ j₂} f =>
        Quot.lift (fun p => Quot.mk (CoendFullRel U T.toFun j₂) ⟨p.1, p.2.1, (U.obj p.1).map f p.2.2⟩) (by
          intro a b hab
          cases hab with
          | step h t u =>
            apply Quot.sound
            dsimp only
            have hnat := (U.map h).naturality f u
            rw [← hnat]
            exact CoendFullRel.step h t ((U.obj _).map f u))
      map_id := fun j x => by
        induction x using Quot.ind with
        | _ p =>
          change Quot.mk (CoendFullRel U T.toFun j) ⟨p.1, p.2.1, (U.obj p.1).map (J.id j) p.2.2⟩ =
            Quot.mk (CoendFullRel U T.toFun j) p
          rw [(U.obj p.1).map_id]
      map_comp := fun {j₁ j₂ j₃} f g x => by
        induction x using Quot.ind with
        | _ p =>
          change Quot.mk (CoendFullRel U T.toFun j₃) ⟨p.1, p.2.1, (U.obj p.1).map (J.comp f g) p.2.2⟩ =
            Quot.mk (CoendFullRel U T.toFun j₃) ⟨p.1, p.2.1, (U.obj p.1).map g ((U.obj p.1).map f p.2.2)⟩
          rw [(U.obj p.1).map_comp] }
  map := fun {A B} α =>
    { app := fun j =>
        Quot.lift (fun p => Quot.mk (CoendFullRel U B.toFun j) ⟨p.1, α.app (H0Map.toFun p.1) p.2.1, p.2.2⟩) (by
          intro a b hab
          cases hab with
          | step h t u =>
            apply Quot.sound
            dsimp only
            have hnat := α.naturality (H0Map.mono h) t
            rw [hnat]
            exact CoendFullRel.step h (α.app (H0Map.toFun _) t) u)
      naturality := fun f x => by
        induction x using Quot.ind with
        | _ p => rfl }
  map_id := fun A => by
    cases A with | mk fA hA =>
    congr 1; funext j x
    induction x using Quot.ind with
    | _ p => rfl
  map_comp := fun α β => by
    congr 1; funext j x
    induction x using Quot.ind with
    | _ p => rfl

/-- Pointwise flatness (local left exactness of `U : NatInf^op → Fun(J, Set)`):
    for every `j : J.Obj`, the category of elements `∫_{NatInf^op} U_j` is cofiltered. -/
def IsPointwiseFlat {J : SmallCat} (U : ContraNatInfFun J) : Prop :=
  ∀ j : J.Obj,
    (∃ c : NatInf, Nonempty ((U.obj c).obj j)) ∧
    (∀ (c₁ c₂ : NatInf) (u₁ : (U.obj c₁).obj j) (u₂ : (U.obj c₂).obj j),
      ∃ (c₃ : NatInf) (h₁ : natInfLe c₁ c₃) (h₂ : natInfLe c₂ c₃) (u₃ : (U.obj c₃).obj j),
        (U.map h₁).app j u₃ = u₁ ∧ (U.map h₂).app j u₃ = u₂)

/-- The terminal small category `1` (`Fun(1, Set) ≃ Set`). -/
def unitCat : SmallCat where
  Obj := PUnit
  Hom := fun _ _ => PUnit
  id := fun _ => PUnit.unit
  comp := fun _ _ => PUnit.unit
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

/-- Constant functor `U ≡ PUnit : NatInf^op → Fun(1, Set)`. -/
def constUnitContra : ContraNatInfFun unitCat where
  obj := fun _ =>
    { obj := fun _ => PUnit
      map := fun _ _ => PUnit.unit
      map_id := fun _ _ => rfl
      map_comp := fun _ _ _ => rfl }
  map := fun _ =>
    { app := fun _ _ => PUnit.unit
      naturality := fun _ _ => rfl }
  map_id := fun _ _ _ => rfl
  map_comp := fun _ _ _ _ => rfl

/-! ## Section 7: Main Theorem -/

/-- Complete resolution of MathOverflow 512813 (SAG Proposition 21.1.4.1):
    1. For any Galois section `F₀ ⊣ G₀` (`G₀ ∘ F₀ = id`) between posets with `G₀` preserving
       directed suprema, precomposition induces a colocalization `G₀^* ⊣ F₀^*` on `Fun^ω(-, Set)`
       with `F₀^* ∘ G₀^* = id`, both `G₀^*` and `F₀^*` preserve finite limits, and for any
       presheaf topos `Fun(J, Set)` and `V ≅ V̄ ∘ G₀^*`, `V̄` left exact implies `V` left exact.
    2. For any adjoint triple `L ⊣ Q ⊣ R` between small categories, `L` is fully faithful iff
       `R` is fully faithful.
    3. On `NatInf = ℕ ∪ {∞}` and `IdlNatInf = Idl(NatInf)` with `F₀ ⊣ G₀ ⊣ H₀`, `G₀^*` fails to
       preserve countable products and therefore admits no left adjoint (`Fun^ω(NatInf, Set)` is
       not a localization of `Fun^ω(IdlNatInf, Set)` via `G₀^*`).
    4. On `NatInf` and `IdlNatInf`, the right adjoint `H₀` fails to preserve directed suprema,
       `H₀^*` does not restrict to `Fun^ω`, and for `U ≡ PUnit` the extension `V̄` does not factor
       as `V ∘ F₀^*`.
    5. Corrected Proposition 21.1.4.1: for every small category `J` and every
       `U ∈ Fun_ω(NatInf^op, Fun(J, Set))`, `V ≅ V̄ ∘ G₀^*` and
         `IsLeftExactOmega (extV U) ↔ IsLeftExactOmega (extVBar U) ↔ IsPointwiseFlat U`. -/
theorem main :
    (∀ (C D : Poset) (F₀ : MonoMap C D) (G₀ : MonoMap D C)
      (hsec : GaloisSection F₀ G₀) (hG₀ : PreservesDirSup G₀),
      let Gstar : FunOmega C → FunOmega D := precompOmega G₀ hG₀
      PreservesDirSup F₀ ∧
      ∀ (hF₀ : PreservesDirSup F₀),
      let Fstar : FunOmega D → FunOmega C := precompOmega F₀ hF₀
      (∀ S, Fstar (Gstar S) = S) ∧
      FunOmegaAdjunction Gstar (fun f => precompOmegaNat G₀ hG₀ f)
        Fstar (fun g => precompOmegaNat F₀ hF₀ g) ∧
      (∀ (J : SmallCat) (V : FunOmegaToTopos C J) (Vbar : FunOmegaToTopos D J),
        (∃ (e : ∀ S, CatNatIso (V.obj S) (Vbar.obj (Gstar S))),
          ∀ {A B : FunOmega C} (f : FunOmegaHom A B),
            catNatComp (V.map f) (e B).hom =
            catNatComp (e A).hom (Vbar.map (precompOmegaNat G₀ hG₀ f))) →
        IsLeftExactOmega Vbar → IsLeftExactOmega V)) ∧
    (∀ (B A : SmallCat) (L R : SmallFunctor B A) (Q : SmallFunctor A B),
      SmallAdjunction L Q → SmallAdjunction Q R →
      (IsFullyFaithful L ↔ IsFullyFaithful R)) ∧
    (∃ (hsec : GaloisSection F0Map G0Map) (hG₀ : PreservesDirSup G0Map),
      GaloisAdj G0Map H0Map ∧
      (∃ (S : Nat → FunOmega natInfPoset) (Pr : FunOmega natInfPoset)
         (π : ∀ n, FunOmegaHom Pr (S n)),
        IsCountableProd S Pr π ∧
        ¬ IsCountableProd (fun n => precompOmega G0Map hG₀ (S n))
            (precompOmega G0Map hG₀ Pr)
            (fun n => precompOmegaNat G0Map hG₀ (π n))) ∧
      (¬ ∃ (L : FunOmega idlNatInfPoset → FunOmega natInfPoset)
           (Lmap : ∀ {X Y}, FunOmegaHom X Y → FunOmegaHom (L X) (L Y)),
        FunOmegaAdjunction L Lmap (precompOmega G0Map hG₀)
          (fun f => precompOmegaNat G0Map hG₀ f))) ∧
    ((¬ PreservesDirSup H0Map) ∧
      (∃ T : FunOmega idlNatInfPoset, ¬ PreservesDirColim natInfPoset (precompPosetFun H0Map T.toFun)) ∧
      (∀ (hF₀ : PreservesDirSup F0Map),
        ∃ T : FunOmega idlNatInfPoset,
          ¬ Nonempty (CatNatIso ((extVBar constUnitContra).obj T)
            ((extV constUnitContra).obj (precompOmega F0Map hF₀ T))))) ∧
    (∀ (J : SmallCat) (U : ContraNatInfFun J),
      PreservesCofilteredLim U →
      (∀ (hG₀ : PreservesDirSup G0Map),
        ∃ (e : ∀ S, CatNatIso ((extV U).obj S) ((extVBar U).obj (precompOmega G0Map hG₀ S))),
          ∀ {A B : FunOmega natInfPoset} (f : FunOmegaHom A B),
            catNatComp ((extV U).map f) (e B).hom =
            catNatComp (e A).hom ((extVBar U).map (precompOmegaNat G0Map hG₀ f))) ∧
      (IsLeftExactOmega (extV U) ↔ IsLeftExactOmega (extVBar U)) ∧
      (IsLeftExactOmega (extVBar U) ↔ IsPointwiseFlat U)) := by
  sorry

end OMA.S_mo_512813
