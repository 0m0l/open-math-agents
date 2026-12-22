import Mathlib.Init

/-!
# Presenting geometric morphisms by geometric morphisms (`mo-442238`)

An $\infty$-topos $\mathcal{E}$ can be presented by a Quillen model 1-topos (for example,
a left Bousfield localization of simplicial presheaves $\mathbf{sPSh}(\mathbf{A})$ with
the injective or projective model structure). This formalization captures the core
mathematical mechanisms governing when a geometric morphism $f^* \dashv f_*$ can be
presented by a Quillen adjunction that is itself a 1-geometric morphism (i.e., whose left
adjoint preserves finite strict 1-limits):

1. **Diaconescu Flatness / Cofiltered Comma Criterion**: For any functor $u : \mathbf{A} \to \mathbf{B}$
   between small categories, the left Kan extension $u_! : \mathrm{PSh}(\mathbf{A}) \to \mathrm{PSh}(\mathbf{B})$
   (left adjoint to precomposition $u^*$) preserves finite strict 1-limits (terminal objects and
   pullbacks) if and only if the comma category $(b \downarrow u)$ is cofiltered for every
   $b \in \mathbf{B}$; in that case $u_!$ also preserves monomorphisms.
2. **Weakly 1-Localic Sufficient Condition**: If $\mathbf{A}$ has all finite limits (terminal
   object, binary products, equalizers) and $u : \mathbf{A} \to \mathbf{B}$ preserves finite
   limits, then $(b \downarrow u)$ is cofiltered for every $b \in \mathbf{B}$, so $u_!$ is a
   1-geometric morphism preserving monomorphisms.
3. **Simplicial Lift, Automatic Injective Cofibrations, and Left Bousfield Localization Descent**:
   - The degreewise simplicial left Kan extension $\mathrm{sLan}_u : \mathrm{sPSh}(\mathbf{A}) \to \mathrm{sPSh}(\mathbf{B})$
     preserves simplicial terminal objects and pullbacks if and only if $(b \downarrow u)$ is
     cofiltered for every $b \in \mathbf{B}$, and in that case preserves all monomorphisms
     (the cofibrations of the injective model structure).
   - In any category, any pullback-preserving functor automatically preserves monomorphisms.
   - For any adjunction $L \dashv R$ between categories equipped with localization classes
     $S_1, S_2$, the following are equivalent: $L$ sends all $S_1$-local equivalences to
     $S_2$-local equivalences; $L$ sends every generator $s \in S_1$ to an $S_2$-local
     equivalence; and $R$ sends every $S_2$-local object to an $S_1$-local object.
4. **Concrete Positive and Negative Benchmarks**:
   - Positive: the walking arrow $\mathbf{2} = \{0 \to 1\} \to \mathbf{1}$ satisfies the
     weakly 1-localic finite-limit condition, yielding a simplicial 1-geometric morphism
     preserving injective cofibrations.
   - Negative: the discrete pair $\mathbf{2}_{\mathrm{disc}} \to \mathbf{1}$ fails the
     cofiltered comma condition and its left Kan extension fails to preserve the terminal
     object (both in presheaves and in simplicial presheaves).
-/

namespace OMA.S_mo_442238

/-- Small category in diagrammatic composition order (`comp f g` is `f` then `g`). -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ x : Obj, Hom x x
  comp : ∀ {x y z : Obj}, Hom x y → Hom y z → Hom x z
  id_comp : ∀ {x y : Obj} (f : Hom x y), comp (id x) f = f
  comp_id : ∀ {x y : Obj} (f : Hom x y), comp f (id y) = f
  assoc : ∀ {w x y z : Obj} (f : Hom w x) (g : Hom x y) (h : Hom y z),
    comp (comp f g) h = comp f (comp g h)

/-- Covariant functor between small categories. -/
structure Functor (C D : SmallCat) where
  obj : C.Obj → D.Obj
  map : ∀ {x y : C.Obj}, C.Hom x y → D.Hom (obj x) (obj y)
  map_id : ∀ x : C.Obj, map (C.id x) = D.id (obj x)
  map_comp : ∀ {x y z : C.Obj} (f : C.Hom x y) (g : C.Hom y z),
    map (C.comp f g) = D.comp (map f) (map g)

/-- Bijection predicate on functions between types. -/
def IsBijective {α β : Type} (f : α → β) : Prop :=
  (∀ x₁ x₂ : α, f x₁ = f x₂ → x₁ = x₂) ∧ (∀ y : β, ∃ x : α, f x = y)

/-- Contravariant presheaf of sets on a small category. -/
structure PSh (A : SmallCat) where
  obj : A.Obj → Type
  map : ∀ {x y : A.Obj}, A.Hom x y → obj y → obj x
  map_id : ∀ (x : A.Obj) (v : obj x), map (A.id x) v = v
  map_comp : ∀ {x y z : A.Obj} (f : A.Hom x y) (g : A.Hom y z) (v : obj z),
    map (A.comp f g) v = map f (map g v)

/-- Natural transformation between presheaves on `A`. -/
structure PShHom {A : SmallCat} (X Y : PSh A) where
  app : ∀ a : A.Obj, X.obj a → Y.obj a
  naturality : ∀ {a₁ a₂ : A.Obj} (g : A.Hom a₁ a₂) (v : X.obj a₂),
    app a₁ (X.map g v) = Y.map g (app a₂ v)

/-- Identity natural transformation on a presheaf. -/
def pshId {A : SmallCat} (X : PSh A) : PShHom X X where
  app _ v := v
  naturality _ _ := rfl

/-- Terminal presheaf on `A`. -/
def termPSh (A : SmallCat) : PSh A where
  obj _ := PUnit
  map _ _ := PUnit.unit
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

/-- Pointwise pullback presheaf of `f : X → Z` and `k : Y → Z`. -/
def pullbackPSh {A : SmallCat} {X Y Z : PSh A} (f : PShHom X Z) (k : PShHom Y Z) : PSh A where
  obj a := { p : X.obj a × Y.obj a // f.app a p.1 = k.app a p.2 }
  map g p :=
    ⟨(X.map g p.val.1, Y.map g p.val.2), by
      rw [f.naturality, k.naturality, p.property]⟩
  map_id a p := by
    apply Subtype.ext
    apply Prod.ext
    · exact X.map_id a p.val.1
    · exact Y.map_id a p.val.2
  map_comp g₁ g₂ p := by
    apply Subtype.ext
    apply Prod.ext
    · exact X.map_comp g₁ g₂ p.val.1
    · exact Y.map_comp g₁ g₂ p.val.2

/-- First projection from a pullback presheaf. -/
def pbFst {A : SmallCat} {X Y Z : PSh A} (f : PShHom X Z) (k : PShHom Y Z) :
    PShHom (pullbackPSh f k) X where
  app _ p := p.val.1
  naturality _ _ := rfl

/-- Second projection from a pullback presheaf. -/
def pbSnd {A : SmallCat} {X Y Z : PSh A} (f : PShHom X Z) (k : PShHom Y Z) :
    PShHom (pullbackPSh f k) Y where
  app _ p := p.val.2
  naturality _ _ := rfl

/-- Monomorphism in `PSh A` (pointwise injective natural transformation). -/
def IsPShMono {A : SmallCat} {X Y : PSh A} (m : PShHom X Y) : Prop :=
  ∀ (a : A.Obj) (x₁ x₂ : X.obj a), m.app a x₁ = m.app a x₂ → x₁ = x₂

/-- Generators of the coend `(u_! X)(b) = ∫^a X(a) × Hom_B(b, u(a))`. -/
structure CoendElem {A B : SmallCat} (u : Functor A B) (X : PSh A) (b : B.Obj) where
  obj : A.Obj
  val : X.obj obj
  mor : B.Hom b (u.obj obj)

/-- One-step coend relation for left Kan extension along `u`. -/
inductive CoendRel {A B : SmallCat} (u : Functor A B) (X : PSh A) (b : B.Obj) :
    CoendElem u X b → CoendElem u X b → Prop where
  | step {a₁ a₂ : A.Obj} (g : A.Hom a₁ a₂) (x : X.obj a₂) (α : B.Hom b (u.obj a₁)) :
      CoendRel u X b ⟨a₂, x, B.comp α (u.map g)⟩ ⟨a₁, X.map g x, α⟩

/-- Object-level value of left Kan extension `(u_! X)(b)`. -/
def lanObj {A B : SmallCat} (u : Functor A B) (X : PSh A) (b : B.Obj) : Type :=
  Quot (CoendRel u X b)

/-- Left Kan extension `u_! : PSh A → PSh B` on objects. -/
def lanPSh {A B : SmallCat} (u : Functor A B) (X : PSh A) : PSh B where
  obj b := lanObj u X b
  map {b₁ b₂} β :=
    Quot.lift (fun e => Quot.mk (CoendRel u X b₁) ⟨e.obj, e.val, B.comp β e.mor⟩) (by
      intro e₁ e₂ h
      cases h with
      | step g x α =>
        rw [← B.assoc]
        exact Quot.sound (CoendRel.step g x (B.comp β α)))
  map_id b q := by
    induction q using Quot.ind with
    | _ e =>
      change Quot.mk (CoendRel u X b) ⟨e.obj, e.val, B.comp (B.id b) e.mor⟩ = Quot.mk _ e
      rw [B.id_comp]
  map_comp β₁ β₂ q := by
    induction q using Quot.ind with
    | _ e =>
      change Quot.mk (CoendRel u X _) ⟨e.obj, e.val, B.comp (B.comp β₁ β₂) e.mor⟩ =
        Quot.mk (CoendRel u X _) ⟨e.obj, e.val, B.comp β₁ (B.comp β₂ e.mor)⟩
      rw [B.assoc]

/-- Left Kan extension `u_! : PSh A → PSh B` on morphisms. -/
def lanMap {A B : SmallCat} (u : Functor A B) {X Y : PSh A} (f : PShHom X Y) :
    PShHom (lanPSh u X) (lanPSh u Y) where
  app b :=
    Quot.lift (fun e => Quot.mk (CoendRel u Y b) ⟨e.obj, f.app e.obj e.val, e.mor⟩) (by
      intro e₁ e₂ h
      cases h with
      | step g x α =>
        rw [f.naturality]
        exact Quot.sound (CoendRel.step g (f.app _ x) α))
  naturality _ q := by
    induction q using Quot.ind with
    | _ _ => rfl

/-- Canonical comparison map `u_!(X ×_Z Y)(b) → (u_! X)(b) ×_{(u_! Z)(b)} (u_! Y)(b)`. -/
def lanPbComparison {A B : SmallCat} (u : Functor A B) {X Y Z : PSh A}
    (f : PShHom X Z) (k : PShHom Y Z) (b : B.Obj) :
    (lanPSh u (pullbackPSh f k)).obj b →
    { p : (lanPSh u X).obj b × (lanPSh u Y).obj b //
      (lanMap u f).app b p.1 = (lanMap u k).app b p.2 } :=
  fun q =>
    ⟨((lanMap u (pbFst f k)).app b q, (lanMap u (pbSnd f k)).app b q), by
      induction q using Quot.ind with
      | _ e =>
        change Quot.mk (CoendRel u Z b) ⟨e.obj, f.app e.obj e.val.val.1, e.mor⟩ =
          Quot.mk (CoendRel u Z b) ⟨e.obj, k.app e.obj e.val.val.2, e.mor⟩
        rw [e.val.property]⟩

/-- `u_!` preserves the terminal presheaf (unique element at every `b`). -/
def PreservesTerminal {A B : SmallCat} (u : Functor A B) : Prop :=
  ∀ b : B.Obj, Nonempty ((lanPSh u (termPSh A)).obj b) ∧
    (∀ x₁ x₂ : (lanPSh u (termPSh A)).obj b, x₁ = x₂)

/-- `u_!` preserves all strict pullbacks of presheaves. -/
def PreservesPullbacks {A B : SmallCat} (u : Functor A B) : Prop :=
  ∀ (X Y Z : PSh A) (f : PShHom X Z) (k : PShHom Y Z) (b : B.Obj),
    IsBijective (lanPbComparison u f k b)

/-- `u_!` preserves all monomorphisms of presheaves. -/
def PreservesMonos {A B : SmallCat} (u : Functor A B) : Prop :=
  ∀ (X Y : PSh A) (m : PShHom X Y), IsPShMono m → IsPShMono (lanMap u m)

/-- Comma category `(b ↓ u)` is cofiltered (equivalently `(b ↓ u)^op` is filtered). -/
def CofilteredComma {A B : SmallCat} (u : Functor A B) (b : B.Obj) : Prop :=
  (∃ (a : A.Obj), Nonempty (B.Hom b (u.obj a))) ∧
  (∀ (a₁ a₂ : A.Obj) (α₁ : B.Hom b (u.obj a₁)) (α₂ : B.Hom b (u.obj a₂)),
    ∃ (a₃ : A.Obj) (α₃ : B.Hom b (u.obj a₃)) (g₁ : A.Hom a₃ a₁) (g₂ : A.Hom a₃ a₂),
      B.comp α₃ (u.map g₁) = α₁ ∧ B.comp α₃ (u.map g₂) = α₂) ∧
  (∀ (a₁ a₂ : A.Obj) (α₁ : B.Hom b (u.obj a₁)) (g₁ g₂ : A.Hom a₁ a₂),
    B.comp α₁ (u.map g₁) = B.comp α₁ (u.map g₂) →
    ∃ (a₀ : A.Obj) (α₀ : B.Hom b (u.obj a₀)) (h : A.Hom a₀ a₁),
      A.comp h g₁ = A.comp h g₂ ∧ B.comp α₀ (u.map h) = α₁)

/-- Small category equipped with all finite limits (terminal, binary products, equalizers). -/
structure HasFiniteLimits (A : SmallCat) where
  term : A.Obj
  toTerm : ∀ x : A.Obj, A.Hom x term
  toTerm_uniq : ∀ (x : A.Obj) (f : A.Hom x term), f = toTerm x
  prod : A.Obj → A.Obj → A.Obj
  fst : ∀ x y : A.Obj, A.Hom (prod x y) x
  snd : ∀ x y : A.Obj, A.Hom (prod x y) y
  pair : ∀ {w x y : A.Obj}, A.Hom w x → A.Hom w y → A.Hom w (prod x y)
  pair_fst : ∀ {w x y : A.Obj} (f : A.Hom w x) (g : A.Hom w y), A.comp (pair f g) (fst x y) = f
  pair_snd : ∀ {w x y : A.Obj} (f : A.Hom w x) (g : A.Hom w y), A.comp (pair f g) (snd x y) = g
  pair_uniq : ∀ {w x y : A.Obj} (h : A.Hom w (prod x y)),
    h = pair (A.comp h (fst x y)) (A.comp h (snd x y))
  eqObj : ∀ {x y : A.Obj}, A.Hom x y → A.Hom x y → A.Obj
  eqMor : ∀ {x y : A.Obj} (f g : A.Hom x y), A.Hom (eqObj f g) x
  eqCond : ∀ {x y : A.Obj} (f g : A.Hom x y), A.comp (eqMor f g) f = A.comp (eqMor f g) g
  eqLift : ∀ {w x y : A.Obj} {f g : A.Hom x y} (h : A.Hom w x),
    A.comp h f = A.comp h g → A.Hom w (eqObj f g)
  eqLift_fac : ∀ {w x y : A.Obj} {f g : A.Hom x y} (h : A.Hom w x)
    (heq : A.comp h f = A.comp h g), A.comp (eqLift h heq) (eqMor f g) = h
  eqLift_uniq : ∀ {w x y : A.Obj} {f g : A.Hom x y} (h : A.Hom w x)
    (heq : A.comp h f = A.comp h g) (k : A.Hom w (eqObj f g)),
    A.comp k (eqMor f g) = h → k = eqLift h heq

/-- Functor `u : A → B` preserves the finite limits of `A` (terminal, products, equalizers). -/
def PreservesFiniteLimits {A B : SmallCat} (hA : HasFiniteLimits A) (u : Functor A B) : Prop :=
  (∀ b : B.Obj, Nonempty (B.Hom b (u.obj hA.term)) ∧
    (∀ f₁ f₂ : B.Hom b (u.obj hA.term), f₁ = f₂)) ∧
  (∀ (b : B.Obj) (a₁ a₂ : A.Obj) (α₁ : B.Hom b (u.obj a₁)) (α₂ : B.Hom b (u.obj a₂)),
    ∃ β : B.Hom b (u.obj (hA.prod a₁ a₂)),
      B.comp β (u.map (hA.fst a₁ a₂)) = α₁ ∧ B.comp β (u.map (hA.snd a₁ a₂)) = α₂) ∧
  (∀ (b : B.Obj) (a₁ a₂ : A.Obj) (g₁ g₂ : A.Hom a₁ a₂) (α : B.Hom b (u.obj a₁)),
    B.comp α (u.map g₁) = B.comp α (u.map g₂) →
    ∃ β : B.Hom b (u.obj (hA.eqObj g₁ g₂)), B.comp β (u.map (hA.eqMor g₁ g₂)) = α)

/-- Order-preserving maps `[m] → [n]` in the simplex category `Δ`. -/
structure DeltaHom (m n : Nat) where
  fn : Fin (m + 1) → Fin (n + 1)
  mono : ∀ i j : Fin (m + 1), i.val ≤ j.val → (fn i).val ≤ (fn j).val

/-- Identity morphism in `Δ`. -/
def deltaId (n : Nat) : DeltaHom n n where
  fn i := i
  mono _ _ h := h

/-- Composition in `Δ`. -/
def deltaComp {l m n : Nat} (f : DeltaHom l m) (g : DeltaHom m n) : DeltaHom l n where
  fn i := g.fn (f.fn i)
  mono i j h := g.mono (f.fn i) (f.fn j) (f.mono i j h)

/-- Simplicial presheaf on a small category `A` (`Δ^op → PSh A`). -/
structure SimpPSh (A : SmallCat) where
  level : Nat → PSh A
  smap : ∀ {m n : Nat}, DeltaHom m n → PShHom (level n) (level m)
  smap_id : ∀ (n : Nat) (a : A.Obj) (v : (level n).obj a),
    (smap (deltaId n)).app a v = v
  smap_comp : ∀ {l m n : Nat} (f : DeltaHom l m) (g : DeltaHom m n)
    (a : A.Obj) (v : (level n).obj a),
    (smap (deltaComp f g)).app a v = (smap f).app a ((smap g).app a v)

/-- Morphism of simplicial presheaves on `A`. -/
structure SimpPShHom {A : SmallCat} (X Y : SimpPSh A) where
  lvl : ∀ n : Nat, PShHom (X.level n) (Y.level n)
  comm : ∀ {m n : Nat} (δ : DeltaHom m n) (a : A.Obj) (v : (X.level n).obj a),
    (lvl m).app a ((X.smap δ).app a v) = (Y.smap δ).app a ((lvl n).app a v)

/-- Terminal simplicial presheaf on `A`. -/
def termSimpPSh (A : SmallCat) : SimpPSh A where
  level _ := termPSh A
  smap _ := pshId (termPSh A)
  smap_id _ _ _ := rfl
  smap_comp _ _ _ _ := rfl

/-- Degreewise simplicial left Kan extension `sLan_u : sPSh A → sPSh B`. -/
def sLanPSh {A B : SmallCat} (u : Functor A B) (X : SimpPSh A) : SimpPSh B where
  level n := lanPSh u (X.level n)
  smap δ := lanMap u (X.smap δ)
  smap_id n b q := by
    induction q using Quot.ind with
    | _ e =>
      change Quot.mk (CoendRel u (X.level n) b) ⟨e.obj, (X.smap (deltaId n)).app e.obj e.val, e.mor⟩ =
        Quot.mk _ e
      rw [X.smap_id]
  smap_comp δ₁ δ₂ b q := by
    induction q using Quot.ind with
    | _ e =>
      change Quot.mk (CoendRel u (X.level _) b)
          ⟨e.obj, (X.smap (deltaComp δ₁ δ₂)).app e.obj e.val, e.mor⟩ =
        Quot.mk (CoendRel u (X.level _) b)
          ⟨e.obj, (X.smap δ₁).app e.obj ((X.smap δ₂).app e.obj e.val), e.mor⟩
      rw [X.smap_comp]

/-- Degreewise simplicial left Kan extension on morphisms. -/
def sLanMap {A B : SmallCat} (u : Functor A B) {X Y : SimpPSh A} (f : SimpPShHom X Y) :
    SimpPShHom (sLanPSh u X) (sLanPSh u Y) where
  lvl n := lanMap u (f.lvl n)
  comm δ b q := by
    induction q using Quot.ind with
    | _ e =>
      change Quot.mk (CoendRel u (Y.level _) b)
          ⟨e.obj, (f.lvl _).app e.obj ((X.smap δ).app e.obj e.val), e.mor⟩ =
        Quot.mk (CoendRel u (Y.level _) b)
          ⟨e.obj, (Y.smap δ).app e.obj ((f.lvl _).app e.obj e.val), e.mor⟩
      rw [f.comm]

/-- Injective cofibration (= levelwise monomorphism) in `sPSh A`. -/
def IsSimpMono {A : SmallCat} {X Y : SimpPSh A} (m : SimpPShHom X Y) : Prop :=
  ∀ n : Nat, IsPShMono (m.lvl n)

/-- `sLan_u` preserves the terminal simplicial presheaf. -/
def PreservesSimpTerminal {A B : SmallCat} (u : Functor A B) : Prop :=
  ∀ (n : Nat) (b : B.Obj),
    Nonempty (((sLanPSh u (termSimpPSh A)).level n).obj b) ∧
    (∀ x₁ x₂ : ((sLanPSh u (termSimpPSh A)).level n).obj b, x₁ = x₂)

/-- `sLan_u` preserves all strict pullbacks of simplicial presheaves. -/
def PreservesSimpPullbacks {A B : SmallCat} (u : Functor A B) : Prop :=
  ∀ (X Y Z : SimpPSh A) (f : SimpPShHom X Z) (k : SimpPShHom Y Z) (n : Nat) (b : B.Obj),
    IsBijective (lanPbComparison u (f.lvl n) (k.lvl n) b)

/-- `sLan_u` preserves all injective cofibrations (monomorphisms). -/
def PreservesSimpMonos {A B : SmallCat} (u : Functor A B) : Prop :=
  ∀ (X Y : SimpPSh A) (m : SimpPShHom X Y), IsSimpMono m → IsSimpMono (sLanMap u m)

/-- Monomorphism in an abstract small category. -/
def IsCatMono {C : SmallCat} {x y : C.Obj} (m : C.Hom x y) : Prop :=
  ∀ {w : C.Obj} (f g : C.Hom w x), C.comp f m = C.comp g m → f = g

/-- Pullback square predicate in an abstract small category. -/
def IsCatPullback {C : SmallCat} {p x y z : C.Obj}
    (π₁ : C.Hom p x) (π₂ : C.Hom p y) (f : C.Hom x z) (g : C.Hom y z) : Prop :=
  C.comp π₁ f = C.comp π₂ g ∧
  ∀ {w : C.Obj} (h₁ : C.Hom w x) (h₂ : C.Hom w y),
    C.comp h₁ f = C.comp h₂ g →
    ∃ u : C.Hom w p, C.comp u π₁ = h₁ ∧ C.comp u π₂ = h₂ ∧
      ∀ v : C.Hom w p, C.comp v π₁ = h₁ → C.comp v π₂ = h₂ → v = u

/-- Functor preserving all pullback squares. -/
def PreservesCatPullbacks {C D : SmallCat} (F : Functor C D) : Prop :=
  ∀ {p x y z : C.Obj} (π₁ : C.Hom p x) (π₂ : C.Hom p y) (f : C.Hom x z) (g : C.Hom y z),
    IsCatPullback π₁ π₂ f g → IsCatPullback (F.map π₁) (F.map π₂) (F.map f) (F.map g)

/-- Functor preserving all monomorphisms. -/
def PreservesCatMonos {C D : SmallCat} (F : Functor C D) : Prop :=
  ∀ {x y : C.Obj} (m : C.Hom x y), IsCatMono m → IsCatMono (F.map m)

/-- Adjunction `L ⊣ R` equipped with generating localization classes `S₁` and `S₂`. -/
structure BousfieldAdjunctionData where
  C : SmallCat
  D : SmallCat
  L : Functor C D
  R : Functor D C
  adjTo : ∀ {x : C.Obj} {y : D.Obj}, D.Hom (L.obj x) y → C.Hom x (R.obj y)
  adjFrom : ∀ {x : C.Obj} {y : D.Obj}, C.Hom x (R.obj y) → D.Hom (L.obj x) y
  left_inv : ∀ {x : C.Obj} {y : D.Obj} (f : D.Hom (L.obj x) y), adjFrom (adjTo f) = f
  right_inv : ∀ {x : C.Obj} {y : D.Obj} (g : C.Hom x (R.obj y)), adjTo (adjFrom g) = g
  nat_left : ∀ {x₁ x₂ : C.Obj} {y : D.Obj} (f : C.Hom x₁ x₂) (h : D.Hom (L.obj x₂) y),
    adjTo (D.comp (L.map f) h) = C.comp f (adjTo h)
  S₁ : ∀ {x y : C.Obj}, C.Hom x y → Prop
  S₂ : ∀ {x y : D.Obj}, D.Hom x y → Prop

/-- `z` is `S`-local if every `s ∈ S` induces a bijection on `Hom(-, z)`. -/
def IsLocalObj {C : SmallCat} (S : ∀ {x y : C.Obj}, C.Hom x y → Prop) (z : C.Obj) : Prop :=
  ∀ {x y : C.Obj} (s : C.Hom x y), S s → IsBijective (fun h : C.Hom y z => C.comp s h)

/-- `f` is an `S`-local equivalence if it induces a bijection on `Hom(-, z)` for all `S`-local `z`. -/
def IsLocalEquiv {C : SmallCat} (S : ∀ {x y : C.Obj}, C.Hom x y → Prop)
    {x y : C.Obj} (f : C.Hom x y) : Prop :=
  ∀ z : C.Obj, IsLocalObj (@S) z → IsBijective (fun h : C.Hom y z => C.comp f h)

/-- Terminal category `1`. -/
def termCat : SmallCat where
  Obj := PUnit
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Walking arrow category `2 = {0 → 1}` (poset `Bool` with `false ≤ true`). -/
def walkArrowCat : SmallCat where
  Obj := Bool
  Hom x y := PLift (x = false ∨ y = true)
  id x := ⟨by cases x <;> simp⟩
  comp {x y z} f g := ⟨by
    rcases f with ⟨hf⟩
    rcases g with ⟨hg⟩
    cases x <;> cases y <;> cases z <;> simp_all⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Unique functor `2 → 1`. -/
def walkArrowToTerm : Functor walkArrowCat termCat where
  obj _ := PUnit.unit
  map _ := PUnit.unit
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Discrete two-object category `2_disc`. -/
def discTwoCat : SmallCat where
  Obj := Bool
  Hom x y := PLift (x = y)
  id _ := ⟨rfl⟩
  comp f g := ⟨f.down.trans g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Unique functor `2_disc → 1`. -/
def discTwoToTerm : Functor discTwoCat termCat where
  obj _ := PUnit.unit
  map _ := PUnit.unit
  map_id _ := rfl
  map_comp _ _ := rfl

/--
Main theorem for `mo-442238` (*Presenting geometric morphisms by geometric morphisms*):

1. **Diaconescu Flatness / Cofiltered Comma Criterion**: For any functor `u : A → B`,
   `u_! : PSh A → PSh B` preserves terminal objects and pullbacks iff `(b ↓ u)` is
   cofiltered for every `b : B.Obj`, and in that case `u_!` preserves all monomorphisms.
2. **Weakly 1-Localic Sufficient Condition**: If `A` has finite limits and `u : A → B`
   preserves finite limits, then `(b ↓ u)` is cofiltered for all `b`, so `u_!` is a
   1-geometric morphism preserving monomorphisms.
3. **Simplicial Lift, Automatic Injective Cofibrations, and Left Bousfield Descent**:
   - `sLan_u : sPSh A → sPSh B` preserves simplicial terminal objects and pullbacks iff
     `(b ↓ u)` is cofiltered for all `b`, in which case it preserves all injective
     cofibrations (monomorphisms).
   - Every pullback-preserving functor automatically preserves monomorphisms.
   - For any adjunction `L ⊣ R` with localization classes `S₁, S₂`, `L` sends all
     `S₁`-local equivalences to `S₂`-local equivalences iff `L` sends every generator in
     `S₁` to an `S₂`-local equivalence iff `R` sends every `S₂`-local object to an
     `S₁`-local object.
4. **Concrete Positive and Negative Benchmarks**:
   - Positive: `walkArrowToTerm : 2 → 1` satisfies the weakly 1-localic finite-limit
     criterion, so `sLan` is a simplicial 1-geometric morphism preserving injective
     cofibrations.
   - Negative: `discTwoToTerm : 2_disc → 1` fails the cofiltered comma condition and
     neither `u_!` nor `sLan_u` preserves the terminal object.
-/
theorem main :
    (∀ (A B : SmallCat) (u : Functor A B),
      ((PreservesTerminal u ∧ PreservesPullbacks u) ↔ (∀ b : B.Obj, CofilteredComma u b)) ∧
      ((∀ b : B.Obj, CofilteredComma u b) → PreservesMonos u)) ∧
    (∀ (A B : SmallCat) (hA : HasFiniteLimits A) (u : Functor A B),
      PreservesFiniteLimits hA u →
        (∀ b : B.Obj, CofilteredComma u b) ∧
        PreservesTerminal u ∧ PreservesPullbacks u ∧ PreservesMonos u) ∧
    ((∀ (A B : SmallCat) (u : Functor A B),
        ((PreservesSimpTerminal u ∧ PreservesSimpPullbacks u) ↔
          (∀ b : B.Obj, CofilteredComma u b)) ∧
        ((∀ b : B.Obj, CofilteredComma u b) → PreservesSimpMonos u)) ∧
      (∀ (C D : SmallCat) (F : Functor C D),
        PreservesCatPullbacks F → PreservesCatMonos F) ∧
      (∀ (M : BousfieldAdjunctionData),
        ((∀ {x y : M.C.Obj} (f : M.C.Hom x y),
            IsLocalEquiv (@M.S₁) f → IsLocalEquiv (@M.S₂) (M.L.map f)) ↔
          (∀ {x y : M.C.Obj} (s : M.C.Hom x y),
            M.S₁ s → IsLocalEquiv (@M.S₂) (M.L.map s))) ∧
        ((∀ {x y : M.C.Obj} (s : M.C.Hom x y),
            M.S₁ s → IsLocalEquiv (@M.S₂) (M.L.map s)) ↔
          (∀ z : M.D.Obj, IsLocalObj (@M.S₂) z → IsLocalObj (@M.S₁) (M.R.obj z))))) ∧
    ((∃ hW : HasFiniteLimits walkArrowCat,
        PreservesFiniteLimits hW walkArrowToTerm ∧
        PreservesSimpTerminal walkArrowToTerm ∧
        PreservesSimpPullbacks walkArrowToTerm ∧
        PreservesSimpMonos walkArrowToTerm) ∧
      (¬ CofilteredComma discTwoToTerm PUnit.unit ∧
        ¬ PreservesTerminal discTwoToTerm ∧
        ¬ PreservesSimpTerminal discTwoToTerm)) := by
  sorry

end OMA.S_mo_442238
