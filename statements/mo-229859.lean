import Mathlib.Logic.Equiv.Defs

/-
MathOverflow 229859:
"Factorization system in a derivator"
https://mathoverflow.net/questions/229859

Formalization of the derivator-theoretic orthogonality relation `f ⊥ g` via the functor
`u : □ → ⧄` (`[1] × [1] → [3]`) and its induced restriction `u^* : S(f, g) → P(f, g)`
between the solution fiber `S(f, g) ⊆ D(⧄)` and the lifting-problem fiber `P(f, g) ⊆ D(□)`:
1. **Derivator Orthogonality ↔ Classical Unique Lifting (`repPrederivator C`)**:
   In the represented prederivator `D_C(J) = C^J` of any category `C`, the restriction map
   `u^* : SolFiber (repPrederivator C) f g → ProbFiber (repPrederivator C) f g` is a
   bijection (i.e., `DerivOrth (repPrederivator C) f g`) if and only if `f` is classically
   left orthogonal to `g` (`ClassicalOrth C f g`: every commutative lifting square has a
   unique diagonal filler).
2. **Factorization System Closure Laws**:
   For any category `C`:
   - Identities are left and right orthogonal to every morphism (`id ⊥ g` and `f ⊥ id`);
   - Left and right orthogonal classes are closed under composition
     (`f₁ ⊥ g → f₂ ⊥ g → (f₁ ∘ f₂) ⊥ g` and `f ⊥ g₁ → f ⊥ g₂ → f ⊥ (g₁ ∘ g₂)`);
   - Self-orthogonal morphisms are two-sided isomorphisms (`f ⊥ f → IsIso C f`).
3. **Non-Degenerate Positive & Negative Witnesses (`FinTypeCat`, (Epi, Mono) system)**:
   - **Positive**: For the non-isomorphism surjection `e : Bool → Unit` and the
     non-isomorphism injection `m : Unit → Bool` (`() ↦ false`), derivator orthogonality
     `DerivOrth (repPrederivator FinTypeCat) e m` holds, while `¬ IsIso FinTypeCat e` and
     `¬ IsIso FinTypeCat m`;
   - **Negative**: In the reversed direction, `¬ DerivOrth (repPrederivator FinTypeCat) m e`
     because a lifting square admits two distinct diagonal fillers (`fun _ => false` and `id`),
     so `u^*` is not injective — separating orthogonal factorization systems from weak ones.
-/

namespace OMA.S_mo_229859

/-- A small category `C`. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

/-- An object of `C^{[1]}`: an arrow `f : dom → cod` in `C`. -/
structure Arrow (C : SmallCat) where
  dom : C.Obj
  cod : C.Obj
  mor : C.Hom dom cod

/-- An object of `C^□` (`□ = [1] × [1]`, the universal lifting problem): a commutative
square with left edge `left`, right edge `right`, top `top`, bottom `bot`. -/
structure LiftingSquare (C : SmallCat) where
  left : Arrow C
  right : Arrow C
  top : C.Hom left.dom right.dom
  bot : C.Hom left.cod right.cod
  comm : C.comp left.mor bot = C.comp top right.mor

/-- An object of `C^⧄` (`⧄ = [3]`, the universal lifting solution): a composable 3-chain
`left : A → B`, `diag : B → C`, `right : C → D`. -/
structure LiftingSolution (C : SmallCat) where
  left : Arrow C
  right : Arrow C
  diag : C.Hom left.cod right.dom

/-- Abstract prederivator slice on `[1]`, `□ = [1] × [1]`, and `⧄ = [3]`, equipped with
`u^* : D(⧄) → D(□)` and edge restrictions `p_L^*, p_R^*, q_L^*, q_R^*` satisfying
`p_L^* ∘ u^* = q_L^*` and `p_R^* ∘ u^* = q_R^*`. -/
structure Prederivator where
  Arr : Type
  Square : Type
  Sol : Type
  uStar : Sol → Square
  pL : Square → Arr
  pR : Square → Arr
  qL : Sol → Arr
  qR : Sol → Arr
  pL_uStar : ∀ X, pL (uStar X) = qL X
  pR_uStar : ∀ X, pR (uStar X) = qR X

/-- The problem fiber `P(f, g) = { Y ∈ D(□) | p_L^* Y = f, p_R^* Y = g }`. -/
def ProbFiber (D : Prederivator) (f g : D.Arr) : Type :=
  { Y : D.Square // D.pL Y = f ∧ D.pR Y = g }

/-- The solution fiber `S(f, g) = { X ∈ D(⧄) | q_L^* X = f, q_R^* X = g }`. -/
def SolFiber (D : Prederivator) (f g : D.Arr) : Type :=
  { X : D.Sol // D.qL X = f ∧ D.qR X = g }

/-- The restriction of `u^* : D(⧄) → D(□)` to `S(f, g) → P(f, g)`. -/
def uStarFiber (D : Prederivator) (f g : D.Arr) (X : SolFiber D f g) : ProbFiber D f g :=
  ⟨D.uStar X.val, ⟨(D.pL_uStar X.val).trans X.property.1, (D.pR_uStar X.val).trans X.property.2⟩⟩

/-- Derivator orthogonality `f ⊥_D g`: `uStarFiber D f g : S(f, g) → P(f, g)` is a bijection
(has a two-sided inverse). -/
def DerivOrth (D : Prederivator) (f g : D.Arr) : Prop :=
  ∃ inv : ProbFiber D f g → SolFiber D f g,
    (∀ X, inv (uStarFiber D f g X) = X) ∧ (∀ Y, uStarFiber D f g (inv Y) = Y)

/-- The represented prederivator `J ↦ C^J` of a small category `C`. -/
def repPrederivator (C : SmallCat) : Prederivator where
  Arr := Arrow C
  Square := LiftingSquare C
  Sol := LiftingSolution C
  uStar X := {
    left := X.left
    right := X.right
    top := C.comp X.left.mor X.diag
    bot := C.comp X.diag X.right.mor
    comm := (C.comp_assoc X.left.mor X.diag X.right.mor).symm
  }
  pL Y := Y.left
  pR Y := Y.right
  qL X := X.left
  qR X := X.right
  pL_uStar _ := rfl
  pR_uStar _ := rfl

/-- Classical constructive orthogonality `f ⊥ g` in a category `C`: every commutative
lifting square `(a, b)` admits a unique diagonal filler `h : B → C`. -/
def ClassicalOrth (C : SmallCat) (f g : Arrow C) : Prop :=
  ∃ lift : (a : C.Hom f.dom g.dom) → (b : C.Hom f.cod g.cod) →
      C.comp f.mor b = C.comp a g.mor → C.Hom f.cod g.dom,
    (∀ a b hab, C.comp f.mor (lift a b hab) = a ∧ C.comp (lift a b hab) g.mor = b) ∧
    (∀ a b hab (h : C.Hom f.cod g.dom),
      C.comp f.mor h = a → C.comp h g.mor = b → h = lift a b hab)

/-- Two-sided isomorphism predicate for an arrow `f : A → B` in `C`. -/
def IsIso (C : SmallCat) (f : Arrow C) : Prop :=
  ∃ inv : C.Hom f.cod f.dom,
    C.comp f.mor inv = C.id f.dom ∧ C.comp inv f.mor = C.id f.cod

/-- Composition of composable arrows `f : A → B` and `g : B → C`. -/
def compArrow (C : SmallCat) {A B D : C.Obj} (f : C.Hom A B) (g : C.Hom B D) : Arrow C :=
  ⟨A, D, C.comp f g⟩

/-- Identity arrow on `A`. -/
def idArrow (C : SmallCat) (A : C.Obj) : Arrow C :=
  ⟨A, A, C.id A⟩

/-! ### Concrete Non-Degenerate Positive & Negative Witnesses -/

/-- Two-object concrete category `FinTypeCat`: objects `Unit` (`false`) and `Bool` (`true`),
morphisms actual functions between them. -/
def finTypeDecode : Bool → Type
  | false => Unit
  | true => Bool

/-- Concrete category of `{Unit, Bool}` and all functions between them. -/
def FinTypeCat : SmallCat where
  Obj := Bool
  Hom a b := finTypeDecode a → finTypeDecode b
  id _ x := x
  comp f g x := g (f x)
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- Non-isomorphism surjection `e : Bool → Unit` in `FinTypeCat`. -/
def epiArr : Arrow FinTypeCat :=
  ⟨true, false, fun _ => ()⟩

/-- Non-isomorphism injection `m : Unit → Bool` (`() ↦ false`) in `FinTypeCat`. -/
def monoArr : Arrow FinTypeCat :=
  ⟨false, true, fun _ => false⟩

/--
Main theorem answering MathOverflow 229859 (*Factorization system in a derivator*):
1. **Derivator Orthogonality ↔ Classical Unique Lifting**:
   For any small category `C` and arrows `f, g : Arrow C`,
   `DerivOrth (repPrederivator C) f g ↔ ClassicalOrth C f g`.
2. **Factorization System Closure Laws**:
   - `ClassicalOrth C (idArrow C A) g` and `ClassicalOrth C f (idArrow C A)`;
   - Left closure under composition:
     `ClassicalOrth C ⟨A, B, f₁⟩ g → ClassicalOrth C ⟨B, D, f₂⟩ g → ClassicalOrth C (compArrow C f₁ f₂) g`;
   - Right closure under composition:
     `ClassicalOrth C f ⟨A, B, g₁⟩ → ClassicalOrth C f ⟨B, D, g₂⟩ → ClassicalOrth C f (compArrow C g₁ g₂)`;
   - Self-orthogonality implies isomorphism: `ClassicalOrth C f f → IsIso C f`.
3. **Non-Degenerate Positive & Negative Witnesses (`FinTypeCat`, (Epi, Mono) system)**:
   - **Positive**: `DerivOrth (repPrederivator FinTypeCat) epiArr monoArr`, while
     `¬ IsIso FinTypeCat epiArr` and `¬ IsIso FinTypeCat monoArr`;
   - **Negative**: `¬ DerivOrth (repPrederivator FinTypeCat) monoArr epiArr` (non-uniqueness
     of diagonal fillers breaks injectivity of `u^*`).
-/
theorem main :
    (∀ (C : SmallCat) (f g : Arrow C),
       DerivOrth (repPrederivator C) f g ↔ ClassicalOrth C f g) ∧
    (∀ (C : SmallCat) (A : C.Obj) (f g : Arrow C),
       ClassicalOrth C (idArrow C A) g ∧ ClassicalOrth C f (idArrow C A)) ∧
    (∀ (C : SmallCat) {A B D : C.Obj} (f₁ : C.Hom A B) (f₂ : C.Hom B D) (g : Arrow C),
       ClassicalOrth C ⟨A, B, f₁⟩ g → ClassicalOrth C ⟨B, D, f₂⟩ g →
       ClassicalOrth C (compArrow C f₁ f₂) g) ∧
    (∀ (C : SmallCat) {A B D : C.Obj} (f : Arrow C) (g₁ : C.Hom A B) (g₂ : C.Hom B D),
       ClassicalOrth C f ⟨A, B, g₁⟩ → ClassicalOrth C f ⟨B, D, g₂⟩ →
       ClassicalOrth C f (compArrow C g₁ g₂)) ∧
    (∀ (C : SmallCat) (f : Arrow C), ClassicalOrth C f f → IsIso C f) ∧
    (DerivOrth (repPrederivator FinTypeCat) epiArr monoArr ∧
     ¬ IsIso FinTypeCat epiArr ∧
     ¬ IsIso FinTypeCat monoArr ∧
     ¬ DerivOrth (repPrederivator FinTypeCat) monoArr epiArr) := by
  sorry

end OMA.S_mo_229859
