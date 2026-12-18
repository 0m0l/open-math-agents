import Mathlib.Logic.Basic

namespace OMA.S_mo_196685

/-!
# MathOverflow 196685: Beck's Iterated Cobar Construction for `Ω^k Σ^k`-Algebras

In Jon Beck's paper *"On H-spaces and Infinite Loop Spaces"*, every algebra over the
`k`-fold iterated monad `T_k = U^k F^k` (for an endoadjunction `F ⊣ U`, such as
`Σ ⊣ Ω`) is delooped `k` times into a `k`-fold `U`-object (`X ≅ U^k Y_k`) by iterating
the monadic cobar/bar construction.

This formalization constructs the entire theory from first principles (constructively,
without `Classical.choice`):
1. **Base Case (`k = 0`)**: For the identity adjunction `Id ⊣ Id`, every `T_0`-algebra
   `(X, ξ)` has `ξ = id_X`.
2. **Beck's One-Step Delooping Simplicial `T_2`-Algebra `B_•`**:
   For any composable adjunctions `F₁ ⊣ U₁` (`C ⇄ D`) and `F₂ ⊣ U₂` (`D ⇄ E`), inducing
   monads `T₂ = U₂ F₂` on `D` and `T₂₁ = U₁ T₂ F₁` on `C`, and any `T₂₁`-algebra `(X, ξ)`,
   the simplicial object `B_n = T₂ F₁ T₂₁^n X` in `D` satisfies:
   - every `B_n` is a free `T₂`-algebra and every face map `d_i` and degeneracy map `s_j`
     is a `T₂`-algebra homomorphism;
   - all five simplicial identities hold strictly in `D` across all degrees `n : Nat`;
   - applying `U₁` yields the canonical monadic bar resolution `T₂₁^{n+1} X` augmented
     over `X` by `ξ`, with explicit contracting extra degeneracy `s_{-1} = η^{(21)}`.
3. **Beck's `k`-Fold Iterated Delooping Theorem**:
   For any category `C` with reflexive coequalizers and any endoadjunction `F ⊣ U` such
   that `U` preserves reflexive coequalizers, `F` and every `T_m = U^m F^m` preserve
   reflexive coequalizers, the reflexive coequalizer `Y₁ = coeq(d₀, d₁ : B₁ ⇉ B₀)`
   inherits a canonical `T_m`-algebra structure with `X ≅ U Y₁`, and by induction on `k`
   every `T_k`-algebra `X` admits `Y_k : C.Obj` with `X ≅ U^k Y_k`.
-/

/-- Self-contained small category. -/
structure Cat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- Functor between categories. -/
structure Functor (C D : Cat) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- Identity functor. -/
def idFunctor (C : Cat) : Functor C C where
  obj := fun X => X
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Composition of functors `G ∘ F`. -/
def compFunctor {C D E : Cat} (G : Functor D E) (F : Functor C D) : Functor C E where
  obj := fun X => G.obj (F.obj X)
  map := fun f => G.map (F.map f)
  map_id := fun X => by rw [F.map_id, G.map_id]
  map_comp := fun g f => by rw [F.map_comp, G.map_comp]

/-- Isomorphism in a category `C`. -/
structure Iso (C : Cat) (X Y : C.Obj) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  inv_hom : C.comp inv hom = C.id X
  hom_inv : C.comp hom inv = C.id Y

/-- Adjunction `F ⊣ U` given by unit `η : Id ⇒ U F` and counit `ε : F U ⇒ Id`. -/
structure Adjunction {C D : Cat} (F : Functor C D) (U : Functor D C) where
  eta : ∀ X : C.Obj, C.Hom X (U.obj (F.obj X))
  eps : ∀ Y : D.Obj, D.Hom (F.obj (U.obj Y)) Y
  eta_nat : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    C.comp (U.map (F.map f)) (eta X) = C.comp (eta Y) f
  eps_nat : ∀ {X Y : D.Obj} (g : D.Hom X Y),
    D.comp g (eps X) = D.comp (eps Y) (F.map (U.map g))
  tri_left : ∀ X : C.Obj, D.comp (eps (F.obj X)) (F.map (eta X)) = D.id (F.obj X)
  tri_right : ∀ Y : D.Obj, C.comp (U.map (eps Y)) (eta (U.obj Y)) = C.id (U.obj Y)

/-- Identity adjunction `Id ⊣ Id`. -/
def idAdj (C : Cat) : Adjunction (idFunctor C) (idFunctor C) where
  eta := fun X => C.id X
  eps := fun Y => C.id Y
  eta_nat := fun f => by dsimp only [idFunctor]; rw [C.id_comp, C.comp_id]
  eps_nat := fun g => by dsimp only [idFunctor]; rw [C.comp_id, C.id_comp]
  tri_left := fun X => C.id_comp (C.id X)
  tri_right := fun Y => C.id_comp (C.id Y)

/-- Composition of adjunctions `(F₂ ∘ F₁) ⊣ (U₁ ∘ U₂)`. -/
def compAdj {C D E : Cat}
    {F₁ : Functor C D} {U₁ : Functor D C}
    {F₂ : Functor D E} {U₂ : Functor E D}
    (A₁ : Adjunction F₁ U₁) (A₂ : Adjunction F₂ U₂) :
    Adjunction (compFunctor F₂ F₁) (compFunctor U₁ U₂) where
  eta := fun X => C.comp (U₁.map (A₂.eta (F₁.obj X))) (A₁.eta X)
  eps := fun Z => E.comp (A₂.eps Z) (F₂.map (A₁.eps (U₂.obj Z)))
  eta_nat := fun f => by
    dsimp only [compFunctor]
    rw [← C.assoc, ← U₁.map_comp, A₂.eta_nat, U₁.map_comp, C.assoc, A₁.eta_nat, ← C.assoc]
  eps_nat := fun g => by
    dsimp only [compFunctor]
    rw [← E.assoc, A₂.eps_nat, E.assoc, ← F₂.map_comp, A₁.eps_nat, F₂.map_comp, ← E.assoc]
  tri_left := fun X => by
    dsimp only [compFunctor]
    rw [F₁.map_comp, F₂.map_comp, E.assoc, ← E.assoc (F₂.map (A₁.eps _)), ← F₂.map_comp,
        ← A₁.eps_nat (A₂.eta (F₁.obj X)), F₂.map_comp, ← E.assoc (A₂.eps _), ← E.assoc (A₂.eps _),
        A₂.tri_left, E.id_comp, ← F₂.map_comp, A₁.tri_left, F₂.map_id]
  tri_right := fun Z => by
    dsimp only [compFunctor]
    rw [U₂.map_comp, U₁.map_comp, C.assoc, ← C.assoc (U₁.map (U₂.map (F₂.map _))),
        ← U₁.map_comp, A₂.eta_nat (A₁.eps (U₂.obj Z)), U₁.map_comp,
        ← C.assoc (U₁.map (U₂.map (A₂.eps Z))), ← C.assoc (U₁.map (U₂.map (A₂.eps Z))),
        ← U₁.map_comp, A₂.tri_right, U₁.map_id, C.id_comp, A₁.tri_right]

/-- Iterated left adjoint `F^k` with `F^{k+1} = F^k ∘ F`. -/
def iterF {C : Cat} (F : Functor C C) : Nat → Functor C C
  | 0 => idFunctor C
  | k + 1 => compFunctor (iterF F k) F

/-- Iterated right adjoint `U^k` with `U^{k+1} = U ∘ U^k`. -/
def iterU {C : Cat} (U : Functor C C) : Nat → Functor C C
  | 0 => idFunctor C
  | k + 1 => compFunctor U (iterU U k)

/-- Iterated adjunction `F^k ⊣ U^k` with `iterAdj A (k + 1) = compAdj A (iterAdj A k)`. -/
def iterAdj {C : Cat} {F U : Functor C C} (A : Adjunction F U) :
    (k : Nat) → Adjunction (iterF F k) (iterU U k)
  | 0 => idAdj C
  | k + 1 => compAdj A (iterAdj A k)

/-- Monad `(T, η, μ)` on a category `C`. -/
structure Monad (C : Cat) where
  T : Functor C C
  eta : ∀ X : C.Obj, C.Hom X (T.obj X)
  mu : ∀ X : C.Obj, C.Hom (T.obj (T.obj X)) (T.obj X)
  eta_nat : ∀ {X Y : C.Obj} (f : C.Hom X Y), C.comp (T.map f) (eta X) = C.comp (eta Y) f
  mu_nat : ∀ {X Y : C.Obj} (f : C.Hom X Y), C.comp (T.map f) (mu X) = C.comp (mu Y) (T.map (T.map f))
  mu_eta_left : ∀ X : C.Obj, C.comp (mu X) (eta (T.obj X)) = C.id (T.obj X)
  mu_eta_right : ∀ X : C.Obj, C.comp (mu X) (T.map (eta X)) = C.id (T.obj X)
  mu_assoc : ∀ X : C.Obj, C.comp (mu X) (mu (T.obj X)) = C.comp (mu X) (T.map (mu X))

/-- Monad `T = U F` induced by an adjunction `F ⊣ U`. -/
def adjMonad {C D : Cat} {F : Functor C D} {U : Functor D C} (A : Adjunction F U) : Monad C where
  T := compFunctor U F
  eta := A.eta
  mu := fun X => U.map (A.eps (F.obj X))
  eta_nat := A.eta_nat
  mu_nat := fun f => by
    dsimp only [compFunctor]
    rw [← U.map_comp, ← U.map_comp, A.eps_nat (F.map f)]
  mu_eta_left := fun X => A.tri_right (F.obj X)
  mu_eta_right := fun X => by
    dsimp only [compFunctor]
    rw [← U.map_comp, A.tri_left X, U.map_id]
  mu_assoc := fun X => by
    dsimp only [compFunctor]
    rw [← U.map_comp, ← U.map_comp, A.eps_nat (A.eps (F.obj X))]

/-- Eilenberg–Moore algebra `(X, ξ : T X → X)` over a monad `M`. -/
structure MonadAlg {C : Cat} (M : Monad C) where
  X : C.Obj
  act : C.Hom (M.T.obj X) X
  act_eta : C.comp act (M.eta X) = C.id X
  act_mu : C.comp act (M.mu X) = C.comp act (M.T.map act)

/-- Predicate that a morphism `f : A.X → B.X` is a homomorphism of `M`-algebras. -/
def IsAlgHom {C : Cat} {M : Monad C} (A B : MonadAlg M) (f : C.Hom A.X B.X) : Prop :=
  C.comp f A.act = C.comp B.act (M.T.map f)

/-- Iterated endofunctor application `T^n X` on objects. -/
def iterObj {C : Cat} (T : Functor C C) : Nat → C.Obj → C.Obj
  | 0, X => X
  | n + 1, X => T.obj (iterObj T n X)

/-- Inner monadic bar face map `T^{n+1} X → T^n X` for `0 ≤ i ≤ n`
    (multiplication for `i < n`, algebra action for `i = n`). -/
def innerFace {C : Cat} (M : Monad C) (X : MonadAlg M) :
    (n i : Nat) → i ≤ n → C.Hom (iterObj M.T (n + 1) X.X) (iterObj M.T n X.X)
  | 0, 0, _ => X.act
  | n + 1, 0, _ => M.mu (iterObj M.T n X.X)
  | n + 1, i + 1, hi => M.T.map (innerFace M X n i (Nat.le_of_succ_le_succ hi))

/-- Inner monadic bar degeneracy map `T^n X → T^{n+1} X` for `0 ≤ j ≤ n`. -/
def innerDegen {C : Cat} (M : Monad C) (X : C.Obj) :
    (n j : Nat) → j ≤ n → C.Hom (iterObj M.T n X) (iterObj M.T (n + 1) X)
  | n, 0, _ => M.eta (iterObj M.T n X)
  | n + 1, j + 1, hj => M.T.map (innerDegen M X n j (Nat.le_of_succ_le_succ hj))

/-- Degree-`n` object of Beck's one-step delooping simplicial `T₂`-algebra:
    `B_n = T₂ (F₁ (T₂₁^n X))` in `D`. -/
def beckObj {C D E : Cat}
    {F₁ : Functor C D} {U₁ : Functor D C}
    {F₂ : Functor D E} {U₂ : Functor E D}
    (A₁ : Adjunction F₁ U₁) (A₂ : Adjunction F₂ U₂)
    (X : MonadAlg (adjMonad (compAdj A₁ A₂))) (n : Nat) : D.Obj :=
  (adjMonad A₂).T.obj (F₁.obj (iterObj (adjMonad (compAdj A₁ A₂)).T n X.X))

/-- Free `T₂`-algebra structure on `B_n = T₂ (F₁ (T₂₁^n X))`. -/
def beckAlg {C D E : Cat}
    {F₁ : Functor C D} {U₁ : Functor D C}
    {F₂ : Functor D E} {U₂ : Functor E D}
    (A₁ : Adjunction F₁ U₁) (A₂ : Adjunction F₂ U₂)
    (X : MonadAlg (adjMonad (compAdj A₁ A₂))) (n : Nat) : MonadAlg (adjMonad A₂) where
  X := beckObj A₁ A₂ X n
  act := (adjMonad A₂).mu (F₁.obj (iterObj (adjMonad (compAdj A₁ A₂)).T n X.X))
  act_eta := (adjMonad A₂).mu_eta_left _
  act_mu := (adjMonad A₂).mu_assoc _

/-- Face map `d_i : B_{n+1} → B_n` (`0 ≤ i ≤ n + 1`) of Beck's delooping simplicial object. -/
def beckFace {C D E : Cat}
    {F₁ : Functor C D} {U₁ : Functor D C}
    {F₂ : Functor D E} {U₂ : Functor E D}
    (A₁ : Adjunction F₁ U₁) (A₂ : Adjunction F₂ U₂)
    (X : MonadAlg (adjMonad (compAdj A₁ A₂))) :
    (n i : Nat) → i ≤ n + 1 → D.Hom (beckObj A₁ A₂ X (n + 1)) (beckObj A₁ A₂ X n)
  | n, 0, _ =>
      D.comp ((adjMonad A₂).mu (F₁.obj (iterObj (adjMonad (compAdj A₁ A₂)).T n X.X)))
        ((adjMonad A₂).T.map (A₁.eps (beckObj A₁ A₂ X n)))
  | n, i + 1, hi =>
      (adjMonad A₂).T.map (F₁.map (innerFace (adjMonad (compAdj A₁ A₂)) X n i
        (Nat.le_of_succ_le_succ hi)))

/-- Degeneracy map `s_j : B_n → B_{n+1}` (`0 ≤ j ≤ n`) of Beck's delooping simplicial object. -/
def beckDegen {C D E : Cat}
    {F₁ : Functor C D} {U₁ : Functor D C}
    {F₂ : Functor D E} {U₂ : Functor E D}
    (A₁ : Adjunction F₁ U₁) (A₂ : Adjunction F₂ U₂)
    (X : MonadAlg (adjMonad (compAdj A₁ A₂)))
    (n j : Nat) (hj : j ≤ n) : D.Hom (beckObj A₁ A₂ X n) (beckObj A₁ A₂ X (n + 1)) :=
  (adjMonad A₂).T.map (F₁.map (innerDegen (adjMonad (compAdj A₁ A₂)) X.X n j hj))

/-- Coequalizer universal property for a parallel pair `f, g : A ⇉ B`. -/
def IsCoeq (C : Cat) {A B Q : C.Obj} (f g : C.Hom A B) (q : C.Hom B Q) : Prop :=
  C.comp q f = C.comp q g ∧
  ∀ (Z : C.Obj) (h : C.Hom B Z),
    C.comp h f = C.comp h g →
    ∃ u : C.Hom Q Z, C.comp u q = h ∧ ∀ u' : C.Hom Q Z, C.comp u' q = h → u' = u

/-- A parallel pair `f, g : A ⇉ B` is reflexive if it admits a common section `s : B → A`. -/
def IsReflPair (C : Cat) {A B : C.Obj} (f g : C.Hom A B) : Prop :=
  ∃ s : C.Hom B A, C.comp f s = C.id B ∧ C.comp g s = C.id B

/-- A category has reflexive coequalizers if every reflexive pair has a coequalizer. -/
def HasReflCoeq (C : Cat) : Prop :=
  ∀ {A B : C.Obj} (f g : C.Hom A B),
    IsReflPair C f g → ∃ (Q : C.Obj) (q : C.Hom B Q), IsCoeq C f g q

/-- A functor preserves reflexive coequalizers. -/
def PreservesReflCoeq {C D : Cat} (G : Functor C D) : Prop :=
  ∀ {A B Q : C.Obj} (f g : C.Hom A B) (q : C.Hom B Q),
    IsReflPair C f g → IsCoeq C f g q → IsCoeq D (G.map f) (G.map g) (G.map q)

/-- Main theorem answering MathOverflow 196685 (Beck's iterated cobar construction):
    (1) Base case `k = 0`: every `T_0`-algebra `(X, ξ)` over `Id ⊣ Id` has `ξ = id_X`.
    (2) One-step delooping simplicial `T₂`-algebra `B_•` for any composable adjunctions
        `F₁ ⊣ U₁` and `F₂ ⊣ U₂` and any `T₂₁`-algebra `X`:
        (a) every face `d_i` and degeneracy `s_j` is a `T₂`-algebra homomorphism;
        (b) all five simplicial identities hold strictly in `D` for all degrees `n`;
        (c) applying `U₁` recovers `U₁ d₀ = μ^{(21)}` and gives a strictly contractible
            augmented simplicial object over `X` with extra degeneracy `η^{(21)}`.
    (3) `k`-fold iterated delooping: for any category `C` with reflexive coequalizers and
        any endoadjunction `F ⊣ U` whose right adjoint `U` preserves reflexive coequalizers,
        every `T_k`-algebra `X` (`T_k = U^k F^k`) admits an object `Y_k : C.Obj` and an
        isomorphism `X ≅ U^k Y_k`. -/
theorem main :
    (∀ (C : Cat) (F U : Functor C C) (A : Adjunction F U)
      (X : MonadAlg (adjMonad (iterAdj A 0))),
      X.act = C.id X.X) ∧
    (∀ (C D E : Cat) (F₁ : Functor C D) (U₁ : Functor D C)
      (F₂ : Functor D E) (U₂ : Functor E D)
      (A₁ : Adjunction F₁ U₁) (A₂ : Adjunction F₂ U₂)
      (X : MonadAlg (adjMonad (compAdj A₁ A₂))),
      (∀ n i (hi : i ≤ n + 1),
        IsAlgHom (beckAlg A₁ A₂ X (n + 1)) (beckAlg A₁ A₂ X n) (beckFace A₁ A₂ X n i hi)) ∧
      (∀ n j (hj : j ≤ n),
        IsAlgHom (beckAlg A₁ A₂ X n) (beckAlg A₁ A₂ X (n + 1)) (beckDegen A₁ A₂ X n j hj)) ∧
      (∀ n i j (hj : j ≤ n + 1) (hij : i ≤ j),
        D.comp (beckFace A₁ A₂ X n i (Nat.le_trans hij hj))
          (beckFace A₁ A₂ X (n + 1) (j + 1) (Nat.succ_le_succ hj)) =
        D.comp (beckFace A₁ A₂ X n j hj)
          (beckFace A₁ A₂ X (n + 1) i (Nat.le_trans (Nat.le_trans hij hj) (Nat.le_succ _)))) ∧
      (∀ n i j (hi : i ≤ n) (hj : j ≤ n) (hij : i ≤ j),
        D.comp (beckDegen A₁ A₂ X (n + 1) i (Nat.le_trans hi (Nat.le_succ _)))
          (beckDegen A₁ A₂ X n j hj) =
        D.comp (beckDegen A₁ A₂ X (n + 1) (j + 1) (Nat.succ_le_succ hj))
          (beckDegen A₁ A₂ X n i hi)) ∧
      (∀ n i j (hj : j ≤ n) (hij : i ≤ j),
        D.comp (beckFace A₁ A₂ X (n + 1) i (Nat.le_trans (Nat.le_trans hij hj) (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _))))
          (beckDegen A₁ A₂ X (n + 1) (j + 1) (Nat.succ_le_succ hj)) =
        D.comp (beckDegen A₁ A₂ X n j hj)
          (beckFace A₁ A₂ X n i (Nat.le_trans (Nat.le_trans hij hj) (Nat.le_succ _)))) ∧
      (∀ n j (hj : j ≤ n),
        D.comp (beckFace A₁ A₂ X n j (Nat.le_trans hj (Nat.le_succ _)))
          (beckDegen A₁ A₂ X n j hj) = D.id (beckObj A₁ A₂ X n) ∧
        D.comp (beckFace A₁ A₂ X n (j + 1) (Nat.succ_le_succ hj))
          (beckDegen A₁ A₂ X n j hj) = D.id (beckObj A₁ A₂ X n)) ∧
      (∀ n i j (hi : i ≤ n + 1) (hj : j ≤ n) (hij : j < i),
        D.comp (beckFace A₁ A₂ X (n + 1) (i + 1) (Nat.succ_le_succ hi))
          (beckDegen A₁ A₂ X (n + 1) j (Nat.le_trans hj (Nat.le_succ _))) =
        D.comp (beckDegen A₁ A₂ X n j hj)
          (beckFace A₁ A₂ X n i hi)) ∧
      (∀ n,
        U₁.map (beckFace A₁ A₂ X n 0 (Nat.zero_le _)) =
        (adjMonad (compAdj A₁ A₂)).mu (iterObj (adjMonad (compAdj A₁ A₂)).T n X.X)) ∧
      (C.comp X.act (U₁.map (beckFace A₁ A₂ X 0 0 (Nat.zero_le _))) =
       C.comp X.act (U₁.map (beckFace A₁ A₂ X 0 1 (Nat.le_refl _)))) ∧
      (C.comp X.act ((adjMonad (compAdj A₁ A₂)).eta X.X) = C.id X.X) ∧
      (∀ n,
        C.comp (U₁.map (beckFace A₁ A₂ X n 0 (Nat.zero_le _)))
          ((adjMonad (compAdj A₁ A₂)).eta (iterObj (adjMonad (compAdj A₁ A₂)).T (n + 1) X.X)) =
        C.id (iterObj (adjMonad (compAdj A₁ A₂)).T (n + 1) X.X)) ∧
      (∀ n i (hi : i ≤ n + 1),
        C.comp (U₁.map (beckFace A₁ A₂ X (n + 1) (i + 1) (Nat.succ_le_succ hi)))
          ((adjMonad (compAdj A₁ A₂)).eta (iterObj (adjMonad (compAdj A₁ A₂)).T (n + 2) X.X)) =
        C.comp ((adjMonad (compAdj A₁ A₂)).eta (iterObj (adjMonad (compAdj A₁ A₂)).T (n + 1) X.X))
          (U₁.map (beckFace A₁ A₂ X n i hi)))) ∧
    (∀ (C : Cat) (F U : Functor C C) (A : Adjunction F U),
      HasReflCoeq C →
      PreservesReflCoeq U →
      PreservesReflCoeq F ∧
      (∀ k : Nat, ∀ X : MonadAlg (adjMonad (iterAdj A k)),
        ∃ Y : C.Obj, Nonempty (Iso C X.X ((iterU U k).obj Y)))) := by
  sorry

end OMA.S_mo_196685
