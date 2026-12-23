import Mathlib.Init

/-!
# Two Models for the Tensor Product of Modules (MathOverflow #416149)

Formalization of the affirmative resolution of MathOverflow #416149:
for any symmetric 1-operad `C` (modeled as a category of operators over `Fin_*`
satisfying the Segal condition, following Lurie, *Higher Algebra*, §2.1.1):

1. **Cartesian Square of Operad Families (Main Conjecture of MO #416149)**:
   Let `CM` be Saul Glasman's 2-colored operad governing pairs `(A, M)` of a
   commutative algebra `A` and an `A`-module `M`, let `Alg_{CM}(C)^⊗` and
   `CAlg(C)^⊗` be the pointwise tensor product operads (HA §3.2.4), let
   `diag : Fin_* × CAlg(C) -> CAlg(C)^⊗` be the diagonal approximation of
   operads (HA 2.4.3.6), and let `Mod(C)^⊗ -> Fin_* × CAlg(C)` be Lurie's
   family of module operads (HA §3.3.3, where morphisms over `(α, φ)` are
   multimorphisms separately `A`-linear along `φ` in each active slot).
   Then the canonical comparison functor `Mod(C)^⊗ -> Alg_{CM}(C)^⊗` makes the
   diagram
   ```
     Mod(C)^⊗ --------------> Alg_{CM}(C)^⊗
        |                           |
        v                           v
   Fin_* × CAlg(C) --diag-->    CAlg(C)^⊗
   ```
   commute strictly and form a **Cartesian (pullback) square of categories**,
   yielding a strict categorical isomorphism
   `Mod(C)^⊗ ≅ (Fin_* × CAlg(C)) ×_{CAlg(C)^⊗} Alg_{CM}(C)^⊗`
   over `Fin_* × CAlg(C)`.
2. **Underlying Category Equivalence**:
   Restricting to `<1> ∈ Fin_*`, the category `Mod(C)` of pairs `(A, M)` is
   isomorphic to `Alg_{CM}(C)` (`OperadMap cmOperad C`).
3. **Concrete Non-Vacuous Model & Relative vs. Pointwise Tensor Product**:
   The symmetric multicategory `F2MultiHom` of finite-dimensional `F_2`-vector
   spaces forms a genuine `Operad1`, the dual numbers `A = F_2[x]/(x^2)` form a
   commutative algebra with regular module `A`, and `dualNumSepEval` defines an
   `F_2`-bilinear map `A × A -> A` (a morphism in the pointwise tensor product
   `A ⊗_{F_2} A`) that is NOT `A`-bilinear (hence not a morphism in
   `Mod(f2Op)^⊗` over `(act2, id A)`), witnessing strict separation between
   the pointwise and relative tensor products.
-/

namespace OMA.S_mo_416149

/-! ### Part 1: Categories, Pullbacks, and `Fin_*` -/

/-- A 1-category with objects and morphisms in `Type`. -/
structure Cat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- A category structure on a fixed object type `Obj` and morphism family `Hom`. -/
structure CatOn (Obj : Type) (Hom : Obj → Obj → Type) where
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- Bundle a `CatOn` into a `Cat` with definitionally equal `Obj` and `Hom`. -/
abbrev CatOn.toCat {Obj : Type} {Hom : Obj → Obj → Type} (C : CatOn Obj Hom) : Cat where
  Obj := Obj
  Hom := Hom
  id := C.id
  comp := C.comp
  id_comp := C.id_comp
  comp_id := C.comp_id
  comp_assoc := C.comp_assoc

/-- A functor between 1-categories. -/
structure Functor (C D : Cat) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- Composition of functors. -/
def Functor.comp {C D E : Cat} (G : Functor D E) (F : Functor C D) : Functor C E where
  obj := fun X => G.obj (F.obj X)
  map := fun f => G.map (F.map f)
  map_id := fun X => by rw [F.map_id, G.map_id]
  map_comp := fun g f => by rw [F.map_comp, G.map_comp]

/-- Identity functor. -/
def Functor.id (C : Cat) : Functor C C where
  obj := fun X => X
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Strict isomorphism of categories. -/
structure CatIso (C D : Cat) where
  toFun : Functor C D
  invFun : Functor D C
  left_inv : invFun.comp toFun = Functor.id C
  right_inv : toFun.comp invFun = Functor.id D

/-- Product of two categories. -/
def prodCat (C D : Cat) : Cat where
  Obj := C.Obj × D.Obj
  Hom := fun X Y => C.Hom X.1 Y.1 × D.Hom X.2 Y.2
  id := fun X => (C.id X.1, D.id X.2)
  comp := fun g f => (C.comp g.1 f.1, D.comp g.2 f.2)
  id_comp := fun f => Prod.ext (C.id_comp f.1) (D.id_comp f.2)
  comp_id := fun f => Prod.ext (C.comp_id f.1) (D.comp_id f.2)
  comp_assoc := fun h g f => Prod.ext (C.comp_assoc h.1 g.1 f.1) (D.comp_assoc h.2 g.2 f.2)

/-- Universal property of a Cartesian (pullback) square of categories:
    `F ∘ p₁ = G ∘ p₂` is a pullback if every cone `(q₁, q₂)` with `F ∘ q₁ = G ∘ q₂`
    factors uniquely through `(p₁, p₂)`. -/
def IsCatPullback {P A B C : Cat}
    (p₁ : Functor P A) (p₂ : Functor P B)
    (F : Functor A C) (G : Functor B C) : Prop :=
  F.comp p₁ = G.comp p₂ ∧
  ∀ (X : Cat) (q₁ : Functor X A) (q₂ : Functor X B),
    F.comp q₁ = G.comp q₂ →
    ∃ (u : Functor X P),
      (p₁.comp u = q₁ ∧ p₂.comp u = q₂) ∧
      ∀ (u' : Functor X P), p₁.comp u' = q₁ → p₂.comp u' = q₂ → u' = u

/-- Explicit pullback category `A ×_C B` for functors `F : A -> C` and `G : B -> C`. -/
def pullbackCat {A B C : Cat} (F : Functor A C) (G : Functor B C) : Cat where
  Obj := { p : A.Obj × B.Obj // F.obj p.1 = G.obj p.2 }
  Hom := fun X Y =>
    { fg : A.Hom X.1.1 Y.1.1 × B.Hom X.1.2 Y.1.2 //
      HEq (F.map fg.1) (G.map fg.2) }
  id := fun X => ⟨(A.id X.1.1, B.id X.1.2), by
    cases X with | mk p hp =>
    dsimp only at hp ⊢
    rw [F.map_id, G.map_id, hp]⟩
  comp := fun {X Y Z} g f => ⟨(A.comp g.1.1 f.1.1, B.comp g.1.2 f.1.2), by
    cases X with | mk px hx =>
    cases Y with | mk py hy =>
    cases Z with | mk pz hz =>
    have h1 := g.2
    have h2 := f.2
    dsimp only at hx hy hz h1 h2 ⊢
    rw [F.map_comp, G.map_comp]
    have hComp : ∀ {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C.Obj}
        (e1 : X₁ = Y₁) (e2 : X₂ = Y₂) (e3 : X₃ = Y₃)
        (g₁ : C.Hom X₂ X₃) (g₂ : C.Hom Y₂ Y₃)
        (f₁ : C.Hom X₁ X₂) (f₂ : C.Hom Y₁ Y₂),
        HEq g₁ g₂ → HEq f₁ f₂ → HEq (C.comp g₁ f₁) (C.comp g₂ f₂) := by
      intro _ _ _ _ _ _ e1 e2 e3 g₁ g₂ f₁ f₂ hg hf
      subst e1; subst e2; subst e3
      rw [eq_of_heq hg, eq_of_heq hf]
    exact hComp hx hy hz _ _ _ _ h1 h2⟩
  id_comp := fun f => Subtype.ext (Prod.ext (A.id_comp f.1.1) (B.id_comp f.1.2))
  comp_id := fun f => Subtype.ext (Prod.ext (A.comp_id f.1.1) (B.comp_id f.1.2))
  comp_assoc := fun h g f =>
    Subtype.ext (Prod.ext (A.comp_assoc h.1.1 g.1.1 f.1.1) (B.comp_assoc h.1.2 g.1.2 f.1.2))

/-- Morphisms in `Fin_*` from `<m>` to `<n>`: pointed maps represented as
    partial functions `Fin m -> Option (Fin n)`. -/
abbrev FinStarHom (m n : Nat) : Type := Fin m → Option (Fin n)

/-- Identity morphism in `Fin_*`. -/
def finStarId (n : Nat) : FinStarHom n n := fun i => some i

/-- Composition in `Fin_*`. -/
def finStarComp {k m n : Nat} (β : FinStarHom m n) (α : FinStarHom k m) : FinStarHom k n :=
  fun i => match α i with
    | none => none
    | some j => β j

/-- The category `Fin_*` of pointed finite sets. -/
def finStarCat : Cat where
  Obj := Nat
  Hom := FinStarHom
  id := finStarId
  comp := finStarComp
  id_comp := fun α => by funext i; unfold finStarComp finStarId; cases α i <;> rfl
  comp_id := fun _ => rfl
  comp_assoc := fun γ β α => by
    funext i; unfold finStarComp
    cases α i with
    | none => rfl
    | some j => cases β j <;> rfl

/-- The `j`-th inert projection `ρ^j : <n> -> <1>` in `Fin_*`. -/
def inertProj (n : Nat) (j : Fin n) : FinStarHom n 1 :=
  fun i => if i = j then some ⟨0, Nat.zero_lt_one⟩ else none

/-- The unique active morphism `<2> -> <1>` in `Fin_*`. -/
def act2 : FinStarHom 2 1 := fun _ => some ⟨0, Nat.zero_lt_one⟩

/-- Canonical product index `Fin a × Fin b -> Fin (a * b)`. -/
def finProdIdx {a b : Nat} (i : Fin a) (j : Fin b) : Fin (a * b) :=
  ⟨i.val * b + j.val, by
    have h1 : i.val * b + j.val < i.val * b + b := Nat.add_lt_add_left j.isLt _
    have h2 : i.val * b + b = (i.val + 1) * b := by rw [Nat.succ_mul]
    have h3 : (i.val + 1) * b ≤ a * b := Nat.mul_le_mul_right b i.isLt
    exact Nat.lt_of_lt_of_le (by rw [← h2]; exact h1) h3⟩

/-- First projection of `Fin (a * b)`. -/
def finFst {a b : Nat} (k : Fin (a * b)) : Fin a :=
  ⟨k.val / b, Decidable.byContradiction fun h =>
    have h1 : a ≤ k.val / b := Nat.le_of_not_lt h
    have h2 : a * b ≤ (k.val / b) * b := Nat.mul_le_mul_right b h1
    have h3 : (k.val / b) * b ≤ k.val := by
      have hm := Nat.div_add_mod k.val b
      rw [Nat.mul_comm] at hm
      exact Nat.le_trans (Nat.le_add_right _ (k.val % b)) (Nat.le_of_eq hm)
    Nat.not_lt_of_ge (Nat.le_trans h2 h3) k.isLt⟩

/-- Second projection of `Fin (a * b)`. -/
def finSnd {a b : Nat} (k : Fin (a * b)) : Fin b :=
  ⟨k.val % b, Nat.mod_lt k.val (by cases b with | zero => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_zero a))) | succ _ => exact Nat.zero_lt_succ _)⟩

/-- Smash product of pointed maps `α : <m> -> <n>` and `γ : <p> -> <q>` in `Fin_*`. -/
def finStarSmash {m n p q : Nat} (α : FinStarHom m n) (γ : FinStarHom p q) :
    FinStarHom (m * p) (n * q) :=
  fun k =>
    match α (finFst k), γ (finSnd k) with
    | some j, some s => some (finProdIdx j s)
    | _, _ => none

/-- Slice projection `<m * p> -> <m>` selecting the `r`-th copy of `<m>`. -/
def sliceLeft (m p : Nat) (r : Fin p) : FinStarHom (m * p) m :=
  fun k => if finSnd k = r then some (finFst k) else none

/-- Slice projection `<m * p> -> <p>` selecting the `i`-th copy of `<p>`. -/
def sliceRight (m p : Nat) (i : Fin m) : FinStarHom (m * p) p :=
  fun k => if finFst k = i then some (finSnd k) else none

/-! ### Part 2: 1-Operads over `Fin_*`, `Comm`, `CM`, and `Alg_O(C)^⊗` -/

/-- A 1-categorical symmetric operad `C^⊗ -> Fin_*` (category of operators
    satisfying the Segal condition on inert projections). -/
structure Operad1 where
  Color : Type
  Hom : (m n : Nat) → (Fin m → Color) → (Fin n → Color) → Type
  over : ∀ {m n X Y}, Hom m n X Y → FinStarHom m n
  id : ∀ {n} (X : Fin n → Color), Hom n n X X
  comp : ∀ {k m n X Y Z}, Hom m n Y Z → Hom k m X Y → Hom k n X Z
  over_id : ∀ {n} (X : Fin n → Color), over (id X) = finStarId n
  over_comp : ∀ {k m n X Y Z} (g : Hom m n Y Z) (f : Hom k m X Y),
    over (comp g f) = finStarComp (over g) (over f)
  id_comp : ∀ {m n X Y} (f : Hom m n X Y), comp (id Y) f = f
  comp_id : ∀ {m n X Y} (f : Hom m n X Y), comp f (id X) = f
  comp_assoc : ∀ {j k m n W X Y Z} (h : Hom m n Y Z) (g : Hom k m X Y) (f : Hom j k W X),
    comp (comp h g) f = comp h (comp g f)
  inert : ∀ {n} (X : Fin n → Color) (j : Fin n), Hom n 1 X (fun _ => X j)
  over_inert : ∀ {n} (X : Fin n → Color) (j : Fin n), over (inert X j) = inertProj n j
  inert_one : ∀ (c : Color),
    inert (fun _ : Fin 1 => c) ⟨0, Nat.zero_lt_one⟩ = id (fun _ => c)
  segal_ext : ∀ {m n X Y} {f₁ f₂ : Hom m n X Y},
    over f₁ = over f₂ →
    (∀ j : Fin n, comp (inert Y j) f₁ = comp (inert Y j) f₂) →
    f₁ = f₂
  segal_mk : ∀ {m n} (α : FinStarHom m n) (X : Fin m → Color) (Y : Fin n → Color)
    (gs : ∀ j : Fin n, Hom m 1 X (fun _ => Y j)),
    (∀ j : Fin n, over (gs j) = finStarComp (inertProj n j) α) →
    Hom m n X Y
  over_segal_mk : ∀ {m n} (α : FinStarHom m n) (X : Fin m → Color) (Y : Fin n → Color)
    (gs : ∀ j : Fin n, Hom m 1 X (fun _ => Y j))
    (hgs : ∀ j : Fin n, over (gs j) = finStarComp (inertProj n j) α),
    over (segal_mk α X Y gs hgs) = α
  inert_comp_segal_mk : ∀ {m n} (α : FinStarHom m n) (X : Fin m → Color) (Y : Fin n → Color)
    (gs : ∀ j : Fin n, Hom m 1 X (fun _ => Y j))
    (hgs : ∀ j : Fin n, over (gs j) = finStarComp (inertProj n j) α) (j : Fin n),
    comp (inert Y j) (segal_mk α X Y gs hgs) = gs j
  comp_active_ext : ∀ {k m n X Y Z} (g : Hom m n Y Z) {f₁ f₂ : Hom k m X Y},
    (∀ i : Fin m, over g i ≠ none → comp (inert Y i) f₁ = comp (inert Y i) f₂) →
    comp g f₁ = comp g f₂

/-- An `Operad1` structure on a fixed color type `Color` and morphism family `Hom`. -/
structure Operad1On (Color : Type)
    (Hom : (m n : Nat) → (Fin m → Color) → (Fin n → Color) → Type) where
  over : ∀ {m n X Y}, Hom m n X Y → FinStarHom m n
  id : ∀ {n} (X : Fin n → Color), Hom n n X X
  comp : ∀ {k m n X Y Z}, Hom m n Y Z → Hom k m X Y → Hom k n X Z
  over_id : ∀ {n} (X : Fin n → Color), over (id X) = finStarId n
  over_comp : ∀ {k m n X Y Z} (g : Hom m n Y Z) (f : Hom k m X Y),
    over (comp g f) = finStarComp (over g) (over f)
  id_comp : ∀ {m n X Y} (f : Hom m n X Y), comp (id Y) f = f
  comp_id : ∀ {m n X Y} (f : Hom m n X Y), comp f (id X) = f
  comp_assoc : ∀ {j k m n W X Y Z} (h : Hom m n Y Z) (g : Hom k m X Y) (f : Hom j k W X),
    comp (comp h g) f = comp h (comp g f)
  inert : ∀ {n} (X : Fin n → Color) (j : Fin n), Hom n 1 X (fun _ => X j)
  over_inert : ∀ {n} (X : Fin n → Color) (j : Fin n), over (inert X j) = inertProj n j
  inert_one : ∀ (c : Color),
    inert (fun _ : Fin 1 => c) ⟨0, Nat.zero_lt_one⟩ = id (fun _ => c)
  segal_ext : ∀ {m n X Y} {f₁ f₂ : Hom m n X Y},
    over f₁ = over f₂ →
    (∀ j : Fin n, comp (inert Y j) f₁ = comp (inert Y j) f₂) →
    f₁ = f₂
  segal_mk : ∀ {m n} (α : FinStarHom m n) (X : Fin m → Color) (Y : Fin n → Color)
    (gs : ∀ j : Fin n, Hom m 1 X (fun _ => Y j)),
    (∀ j : Fin n, over (gs j) = finStarComp (inertProj n j) α) →
    Hom m n X Y
  over_segal_mk : ∀ {m n} (α : FinStarHom m n) (X : Fin m → Color) (Y : Fin n → Color)
    (gs : ∀ j : Fin n, Hom m 1 X (fun _ => Y j))
    (hgs : ∀ j : Fin n, over (gs j) = finStarComp (inertProj n j) α),
    over (segal_mk α X Y gs hgs) = α
  inert_comp_segal_mk : ∀ {m n} (α : FinStarHom m n) (X : Fin m → Color) (Y : Fin n → Color)
    (gs : ∀ j : Fin n, Hom m 1 X (fun _ => Y j))
    (hgs : ∀ j : Fin n, over (gs j) = finStarComp (inertProj n j) α) (j : Fin n),
    comp (inert Y j) (segal_mk α X Y gs hgs) = gs j
  comp_active_ext : ∀ {k m n X Y Z} (g : Hom m n Y Z) {f₁ f₂ : Hom k m X Y},
    (∀ i : Fin m, over g i ≠ none → comp (inert Y i) f₁ = comp (inert Y i) f₂) →
    comp g f₁ = comp g f₂

/-- Bundle an `Operad1On` into an `Operad1` with definitionally equal `Color` and `Hom`. -/
abbrev Operad1On.toOperad1 {Color : Type}
    {Hom : (m n : Nat) → (Fin m → Color) → (Fin n → Color) → Type}
    (O : Operad1On Color Hom) : Operad1 where
  Color := Color
  Hom := Hom
  over := O.over
  id := O.id
  comp := O.comp
  over_id := O.over_id
  over_comp := O.over_comp
  id_comp := O.id_comp
  comp_id := O.comp_id
  comp_assoc := O.comp_assoc
  inert := O.inert
  over_inert := O.over_inert
  inert_one := O.inert_one
  segal_ext := O.segal_ext
  segal_mk := O.segal_mk
  over_segal_mk := O.over_segal_mk
  inert_comp_segal_mk := O.inert_comp_segal_mk
  comp_active_ext := O.comp_active_ext

/-- Transport a morphism in an `Operad1` along equalities of source/target colorings. -/
def operadCast {C : Operad1} {m n : Nat}
    {X X' : Fin m → C.Color} {Y Y' : Fin n → C.Color}
    (hX : X = X') (hY : Y = Y') (f : C.Hom m n X Y) : C.Hom m n X' Y' :=
  hX ▸ hY ▸ f

/-- Underlying total category of an `Operad1`. -/
def operadCat (C : Operad1) : Cat where
  Obj := (n : Nat) × (Fin n → C.Color)
  Hom := fun X Y => C.Hom X.1 Y.1 X.2 Y.2
  id := fun X => C.id X.2
  comp := fun g f => C.comp g f
  id_comp := fun f => C.id_comp f
  comp_id := fun f => C.comp_id f
  comp_assoc := fun h g f => C.comp_assoc h g f

/-- A map of 1-operads over `Fin_*` (preserving inert projections). -/
structure OperadMap (O C : Operad1) where
  obj : O.Color → C.Color
  map : ∀ {m n X Y}, O.Hom m n X Y → C.Hom m n (fun i => obj (X i)) (fun j => obj (Y j))
  over_map : ∀ {m n X Y} (f : O.Hom m n X Y), C.over (map f) = O.over f
  map_id : ∀ {n} (X : Fin n → O.Color), map (O.id X) = C.id (fun i => obj (X i))
  map_comp : ∀ {k m n X Y Z} (g : O.Hom m n Y Z) (f : O.Hom k m X Y),
    map (O.comp g f) = C.comp (map g) (map f)
  map_inert : ∀ {n} (X : Fin n → O.Color) (j : Fin n),
    map (O.inert X j) = C.inert (fun i => obj (X i)) j

/-- Composition of operad maps. -/
def OperadMap.comp {O₁ O₂ O₃ : Operad1} (G : OperadMap O₂ O₃) (F : OperadMap O₁ O₂) :
    OperadMap O₁ O₃ where
  obj := fun c => G.obj (F.obj c)
  map := fun f => G.map (F.map f)
  over_map := fun f => by rw [G.over_map, F.over_map]
  map_id := fun X => by rw [F.map_id, G.map_id]
  map_comp := fun g f => by rw [F.map_comp, G.map_comp]
  map_inert := fun X j => by rw [F.map_inert, G.map_inert]

/-- Functor on total categories induced by an `OperadMap`. -/
def operadMapFunctor {O C : Operad1} (F : OperadMap O C) :
    Functor (operadCat O) (operadCat C) where
  obj := fun X => ⟨X.1, fun i => F.obj (X.2 i)⟩
  map := fun f => F.map f
  map_id := fun X => F.map_id X.2
  map_comp := fun g f => F.map_comp g f

/-- The commutative operad `Comm^⊗ = Fin_*`. -/
abbrev commOperad : Operad1 where
  Color := PUnit
  Hom := fun m n _ _ => FinStarHom m n
  over := fun α => α
  id := fun {n} _ => finStarId n
  comp := fun β α => finStarComp β α
  over_id := fun _ => rfl
  over_comp := fun _ _ => rfl
  id_comp := fun α => finStarCat.id_comp α
  comp_id := fun α => finStarCat.comp_id α
  comp_assoc := fun γ β α => finStarCat.comp_assoc γ β α
  inert := fun {n} _ j => inertProj n j
  over_inert := fun _ _ => rfl
  inert_one := fun _ => by
    funext ⟨i, hi⟩
    have h0 : i = 0 := Nat.lt_one_iff.1 hi
    subst h0; rfl
  segal_ext := fun hα _ => hα
  segal_mk := fun α _ _ _ _ => α
  over_segal_mk := fun _ _ _ _ _ => rfl
  inert_comp_segal_mk := fun _ _ _ _ hgs j => (hgs j).symm
  comp_active_ext := fun {k m n _ _ _} g {f₁ f₂} hact => by
    funext x
    dsimp only [finStarComp]
    cases hf1 : f₁ x with
    | none =>
      cases hf2 : f₂ x with
      | none => rfl
      | some i =>
        dsimp only
        cases hg : g i with
        | none => rfl
        | some j =>
          have h := congrFun (hact i (by rw [hg]; intro h; cases h)) x
          dsimp only [finStarComp, inertProj] at h
          rw [hf1, hf2] at h; dsimp only at h; rw [if_pos rfl] at h
          cases h
    | some i =>
      dsimp only
      cases hg : g i with
      | none =>
        cases hf2 : f₂ x with
        | none => rfl
        | some i₂ =>
          dsimp only
          cases hg₂ : g i₂ with
          | none => rfl
          | some j₂ =>
            have h := congrFun (hact i₂ (by rw [hg₂]; intro h; cases h)) x
            dsimp only [finStarComp, inertProj] at h
            rw [hf1, hf2] at h; dsimp only at h; rw [if_pos rfl] at h
            cases Decidable.em (i = i₂) with
            | inl heq => rw [heq, hg₂] at hg; cases hg
            | inr hne => rw [if_neg hne] at h; cases h
      | some j =>
        have h := congrFun (hact i (by rw [hg]; intro h; cases h)) x
        dsimp only [finStarComp, inertProj] at h
        rw [hf1] at h; dsimp only at h; rw [if_pos rfl] at h
        cases hf2 : f₂ x with
        | none => rw [hf2] at h; cases h
        | some i₂ =>
          dsimp only
          rw [hf2] at h; dsimp only at h
          cases Decidable.em (i₂ = i) with
          | inl heq => rw [heq, hg]
          | inr hne => rw [if_neg hne] at h; cases h

/-- Validity predicate for Saul Glasman's 2-colored operad `CM^⊗`
    (`false = alg`, `true = mod`): algebra outputs receive only algebra inputs;
    module outputs receive exactly one module input (and arbitrary algebra inputs). -/
def CMValid {m n : Nat} (α : FinStarHom m n) (c : Fin m → Bool) (d : Fin n → Bool) : Prop :=
  ∀ j : Fin n,
    match d j with
    | false => ∀ i : Fin m, α i = some j → c i = false
    | true => ∃ i₀ : Fin m, α i₀ = some j ∧ c i₀ = true ∧
        ∀ i : Fin m, α i = some j → c i = true → i = i₀

/-- Saul Glasman's 2-colored operad `CM^⊗` parametrizing pairs `(A, M)` of a
    commutative algebra and a module over it. -/
def cmOperad : Operad1 where
  Color := Bool
  Hom := fun m n c d => { α : FinStarHom m n // CMValid α c d }
  over := fun f => f.1
  id := fun {n} c => ⟨finStarId n, fun j => by
    cases hdj : c j with
    | false =>
      intro i hi
      have hij : i = j := Option.some.inj hi
      rw [hij]; exact hdj
    | true =>
      refine ⟨j, rfl, hdj, fun i hi _ => Option.some.inj hi⟩⟩
  comp := fun {k m n} {b c d} β α => ⟨finStarComp β.1 α.1, fun j => by
    have hβ := β.2 j
    cases hdj : d j with
    | false =>
      rw [hdj] at hβ
      intro i hi
      dsimp only [finStarComp] at hi
      cases hαi : α.1 i with
      | none => rw [hαi] at hi; cases hi
      | some r =>
        rw [hαi] at hi
        have hcr : c r = false := hβ r hi
        have hαr := α.2 r
        rw [hcr] at hαr
        exact hαr i hαi
    | true =>
      rw [hdj] at hβ
      obtain ⟨r₀, hβr₀, hcr₀, hβuniq⟩ := hβ
      have hαr₀ := α.2 r₀
      rw [hcr₀] at hαr₀
      obtain ⟨i₀, hαi₀, hbi₀, hαuniq⟩ := hαr₀
      refine ⟨i₀, ?_, hbi₀, ?_⟩
      · dsimp only [finStarComp]; rw [hαi₀]; exact hβr₀
      · intro i hi hbi
        dsimp only [finStarComp] at hi
        cases hαi : α.1 i with
        | none => rw [hαi] at hi; cases hi
        | some r =>
          rw [hαi] at hi
          have hcr : c r = true := by
            cases hcr' : c r with
            | true => rfl
            | false =>
              have hαr := α.2 r
              rw [hcr'] at hαr
              have hbf := hαr i hαi
              rw [hbi] at hbf; cases hbf
          have hr : r = r₀ := hβuniq r hi hcr
          subst hr
          exact hαuniq i hαi hbi⟩
  over_id := fun _ => rfl
  over_comp := fun _ _ => rfl
  id_comp := fun f => Subtype.ext (finStarCat.id_comp f.1)
  comp_id := fun f => Subtype.ext (finStarCat.comp_id f.1)
  comp_assoc := fun h g f => Subtype.ext (finStarCat.comp_assoc h.1 g.1 f.1)
  inert := fun {n} c j => ⟨inertProj n j, fun ⟨z, hz⟩ => by
    have hz0 : z = 0 := Nat.lt_one_iff.1 hz
    subst hz0
    cases hcj : c j with
    | false =>
      intro i hi
      dsimp only [inertProj] at hi
      cases Decidable.em (i = j) with
      | inl hij =>
        rw [hij]; exact hcj
      | inr hij =>
        rw [if_neg hij] at hi; cases hi
    | true =>
      refine ⟨j, by dsimp only [inertProj]; rw [if_pos rfl], hcj, fun i hi _ => ?_⟩
      dsimp only [inertProj] at hi
      cases Decidable.em (i = j) with
      | inl hij =>
        exact hij
      | inr hij =>
        rw [if_neg hij] at hi; cases hi⟩
  over_inert := fun _ _ => rfl
  inert_one := fun _ => Subtype.ext (commOperad.inert_one ())
  segal_ext := fun hα _ => Subtype.ext hα
  segal_mk := fun {m n} α c d gs hgs => ⟨α, fun j => by
    have hgj := (gs j).2 ⟨0, Nat.zero_lt_one⟩
    dsimp only at hgj
    have hoj := hgs j
    generalize hgv : (gs j).val = g at hgj hoj
    cases hdj : d j with
    | false =>
      rw [hdj] at hgj
      intro i hi
      apply hgj i
      rw [hoj]
      dsimp only [finStarComp, inertProj]
      rw [hi]; dsimp only; rw [if_pos rfl]
    | true =>
      rw [hdj] at hgj
      obtain ⟨i₀, hgi₀, hci₀, hguniq⟩ := hgj
      rw [hoj] at hgi₀
      dsimp only [finStarComp, inertProj] at hgi₀
      have hαi₀ : α i₀ = some j := by
        cases h : α i₀ with
        | none => rw [h] at hgi₀; cases hgi₀
        | some r =>
          rw [h] at hgi₀
          cases Decidable.em (r = j) with
          | inl hrj =>
            rw [hrj]
          | inr hrj =>
            dsimp only at hgi₀; rw [if_neg hrj] at hgi₀; cases hgi₀
      refine ⟨i₀, hαi₀, hci₀, fun i hi hci => hguniq i ?_ hci⟩
      rw [hoj]
      dsimp only [finStarComp, inertProj]
      rw [hi]; dsimp only; rw [if_pos rfl]⟩
  over_segal_mk := fun _ _ _ _ _ => rfl
  inert_comp_segal_mk := fun _ _ _ _ hgs j => Subtype.ext (hgs j).symm
  comp_active_ext := fun {k m n _ _ _} g {f₁ f₂} hact =>
    Subtype.ext (commOperad.comp_active_ext (X := fun _ => ()) (Y := fun _ => ()) (Z := fun _ => ())
      g.1 (f₁ := f₁.1) (f₂ := f₂.1) (fun i hi => congrArg Subtype.val (hact i hi)))

/-- Canonical operad inclusion `Comm^⊗ -> CM^⊗` selecting the algebra color `false`. -/
def commToCM : OperadMap commOperad cmOperad where
  obj := fun _ => false
  map := fun α => ⟨α, fun _ _ _ => rfl⟩
  over_map := fun _ => rfl
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl
  map_inert := fun _ _ => rfl

/-- Helper: inert slice morphism in `C` from `(m * p)` inputs to `m` inputs at slice `r`. -/
def operadSliceLeft (C : Operad1) {m p : Nat} (X : Fin m → Fin p → C.Color) (r : Fin p) :
    C.Hom (m * p) m (fun k => X (finFst k) (finSnd k)) (fun i => X i r) :=
  C.segal_mk (sliceLeft m p r)
    (fun k => X (finFst k) (finSnd k)) (fun i => X i r)
    (fun i =>
      have hp : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le r.val) r.isLt
      have hEq : X (finFst (finProdIdx i r)) (finSnd (finProdIdx i r)) = X i r := by
        have hf : finFst (finProdIdx i r) = i := Fin.ext (by
          dsimp only [finFst, finProdIdx]
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt r.isLt, Nat.zero_add])
        have hs : finSnd (finProdIdx i r) = r := Fin.ext (by
          dsimp only [finSnd, finProdIdx]
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt])
        rw [hf, hs]
      operadCast rfl (congrArg (fun c _ => c) hEq) (C.inert (fun k => X (finFst k) (finSnd k)) (finProdIdx i r)))
    (fun i => by
      have hp : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le r.val) r.isLt
      have hf : finFst (finProdIdx i r) = i := Fin.ext (by
        dsimp only [finFst, finProdIdx]
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt r.isLt, Nat.zero_add])
      have hs : finSnd (finProdIdx i r) = r := Fin.ext (by
        dsimp only [finSnd, finProdIdx]
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt])
      have hCastOver : ∀ {Y₁ Y₂ : Fin 1 → C.Color} (hY : Y₁ = Y₂)
          (f : C.Hom (m * p) 1 (fun k => X (finFst k) (finSnd k)) Y₁),
          C.over (operadCast rfl hY f) = C.over f := fun hY _ => by subst hY; rfl
      rw [hCastOver, C.over_inert]
      funext k
      dsimp only [finStarComp, inertProj, sliceLeft]
      cases Decidable.em (k = finProdIdx i r) with
      | inl hk =>
        subst hk; rw [if_pos rfl, if_pos hs, hf]; dsimp only; rw [if_pos rfl]
      | inr hk =>
        rw [if_neg hk]
        cases Decidable.em (finSnd k = r) with
        | inl hsr =>
          rw [if_pos hsr]
          cases Decidable.em (finFst k = i) with
          | inl hfi =>
            exfalso; apply hk; apply Fin.ext; dsimp only [finProdIdx]
            rw [← hfi, ← hsr]; dsimp only [finFst, finSnd]; rw [Nat.mul_comm (k.val / p) p]
            exact (Nat.div_add_mod k.val p).symm
          | inr hfi =>
            dsimp only; rw [if_neg hfi]
        | inr hsr =>
          rw [if_neg hsr])

/-- Helper: inert slice morphism in `C` from `(m * p)` inputs to `p` inputs at slice `i`. -/
def operadSliceRight (C : Operad1) {m p : Nat} (X : Fin m → Fin p → C.Color) (i : Fin m) :
    C.Hom (m * p) p (fun k => X (finFst k) (finSnd k)) (fun r => X i r) :=
  C.segal_mk (sliceRight m p i)
    (fun k => X (finFst k) (finSnd k)) (fun r => X i r)
    (fun r =>
      have hp : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le r.val) r.isLt
      have hEq : X (finFst (finProdIdx i r)) (finSnd (finProdIdx i r)) = X i r := by
        have hf : finFst (finProdIdx i r) = i := Fin.ext (by
          dsimp only [finFst, finProdIdx]
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt r.isLt, Nat.zero_add])
        have hs : finSnd (finProdIdx i r) = r := Fin.ext (by
          dsimp only [finSnd, finProdIdx]
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt])
        rw [hf, hs]
      operadCast rfl (congrArg (fun c _ => c) hEq) (C.inert (fun k => X (finFst k) (finSnd k)) (finProdIdx i r)))
    (fun r => by
      have hp : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le r.val) r.isLt
      have hf : finFst (finProdIdx i r) = i := Fin.ext (by
        dsimp only [finFst, finProdIdx]
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt r.isLt, Nat.zero_add])
      have hs : finSnd (finProdIdx i r) = r := Fin.ext (by
        dsimp only [finSnd, finProdIdx]
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt])
      have hCastOver : ∀ {Y₁ Y₂ : Fin 1 → C.Color} (hY : Y₁ = Y₂)
          (f : C.Hom (m * p) 1 (fun k => X (finFst k) (finSnd k)) Y₁),
          C.over (operadCast rfl hY f) = C.over f := fun hY _ => by subst hY; rfl
      rw [hCastOver, C.over_inert]
      funext k
      dsimp only [finStarComp, inertProj, sliceRight]
      cases Decidable.em (k = finProdIdx i r) with
      | inl hk =>
        subst hk; rw [if_pos rfl, if_pos hf, hs]; dsimp only; rw [if_pos rfl]
      | inr hk =>
        rw [if_neg hk]
        cases Decidable.em (finFst k = i) with
        | inl hfi =>
          rw [if_pos hfi]
          cases Decidable.em (finSnd k = r) with
          | inl hsr =>
            exfalso; apply hk; apply Fin.ext; dsimp only [finProdIdx]
            rw [← hfi, ← hsr]; dsimp only [finFst, finSnd]; rw [Nat.mul_comm (k.val / p) p]
            exact (Nat.div_add_mod k.val p).symm
          | inr hsr =>
            dsimp only; rw [if_neg hsr]
        | inr hfi =>
          rw [if_neg hfi])

/-- Grid coloring `Fin (m * p) -> C.Color` from `F : Fin m -> OperadMap O C`
    and `X : Fin p -> O.Color`. -/
abbrev gridColor {O C : Operad1} {m p : Nat}
    (F : Fin m → OperadMap O C) (X : Fin p → O.Color) (k : Fin (m * p)) : C.Color :=
  (F (finFst k)).obj (X (finSnd k))

/-- Smash-product action of a family `app` of morphisms over `α` on `q` copies `Y`. -/
def algAppGrid {O C : Operad1} {m n q : Nat} {α : FinStarHom m n}
    {F : Fin m → OperadMap O C} {G : Fin n → OperadMap O C}
    (app : ∀ c : O.Color, C.Hom m n (fun i => (F i).obj c) (fun j => (G j).obj c))
    (happ : ∀ c : O.Color, C.over (app c) = α)
    (Y : Fin q → O.Color) :
    C.Hom (m * q) (n * q) (gridColor F Y) (gridColor G Y) :=
  C.segal_mk (finStarSmash α (finStarId q)) (gridColor F Y) (gridColor G Y)
    (fun js =>
      C.comp (C.inert (fun j' => (G j').obj (Y (finSnd js))) (finFst js))
        (C.comp (app (Y (finSnd js)))
          (operadSliceLeft C (fun i r => (F i).obj (Y r)) (finSnd js))))
    (fun js => by
      have hq : 0 < q := by cases q with | zero => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq js.isLt (Nat.mul_zero n))) | succ _ => exact Nat.zero_lt_succ _
      rw [C.over_comp, C.over_comp, C.over_inert, happ (Y (finSnd js))]; dsimp only [operadSliceLeft]; rw [C.over_segal_mk]
      funext k
      dsimp only [finStarComp, inertProj, sliceLeft, finStarSmash, finStarId]
      cases Decidable.em (finSnd k = finSnd js) with
      | inl hsk =>
        rw [if_pos hsk]
        dsimp only
        cases hα : α (finFst k) with
        | none => rfl
        | some j' =>
          dsimp only
          cases Decidable.em (j' = finFst js) with
          | inl hj' =>
            subst hj'
            have hjsEq : finProdIdx (finFst js) (finSnd k) = js := by
              rw [hsk]; apply Fin.ext; dsimp only [finProdIdx, finFst, finSnd]
              rw [Nat.mul_comm]; exact Nat.div_add_mod js.val q
            rw [if_pos rfl, if_pos hjsEq]
          | inr hj' =>
            have hjsNe : finProdIdx j' (finSnd k) ≠ js := by
              intro hEq; apply hj'
              have h1 := congrArg (fun z : Fin (n * q) => z.val / q) hEq
              dsimp only [finProdIdx] at h1
              rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hq,
                  Nat.div_eq_of_lt (finSnd k).isLt, Nat.zero_add] at h1
              exact Fin.ext h1
            rw [if_neg hj', if_neg hjsNe]
      | inr hsk =>
        rw [if_neg hsk]
        cases hα : α (finFst k) with
        | none => rfl
        | some j' =>
          dsimp only
          have hjsNe : finProdIdx j' (finSnd k) ≠ js := by
            intro hEq; apply hsk
            have h1 := congrArg (fun z : Fin (n * q) => z.val % q) hEq
            dsimp only [finProdIdx] at h1
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left,
                Nat.mod_eq_of_lt (finSnd k).isLt] at h1
            exact Fin.ext h1
          rw [if_neg hjsNe])

/-- Pointwise operation of `u : O.Hom p q X Y` on an `m`-tuple `F : Fin m -> OperadMap O C`. -/
def algOpGrid {O C : Operad1} {m p q : Nat}
    (F : Fin m → OperadMap O C) {X : Fin p → O.Color} {Y : Fin q → O.Color}
    (u : O.Hom p q X Y) :
    C.Hom (m * p) (m * q) (gridColor F X) (gridColor F Y) :=
  C.segal_mk (finStarSmash (finStarId m) (O.over u)) (gridColor F X) (gridColor F Y)
    (fun is =>
      C.comp (C.inert (fun r => (F (finFst is)).obj (Y r)) (finSnd is))
        (C.comp ((F (finFst is)).map u)
          (operadSliceRight C (fun i' r => (F i').obj (X r)) (finFst is))))
    (fun is => by
      have hq : 0 < q := by cases q with | zero => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq is.isLt (Nat.mul_zero m))) | succ _ => exact Nat.zero_lt_succ _
      rw [C.over_comp, C.over_comp, C.over_inert, (F (finFst is)).over_map u]; dsimp only [operadSliceRight]; rw [C.over_segal_mk]
      funext k
      dsimp only [finStarComp, inertProj, sliceRight, finStarSmash, finStarId]
      cases Decidable.em (finFst k = finFst is) with
      | inl hik =>
        rw [if_pos hik]
        dsimp only
        cases hu : O.over u (finSnd k) with
        | none => rfl
        | some s' =>
          dsimp only
          cases Decidable.em (s' = finSnd is) with
          | inl hs' =>
            subst hs'
            have hisEq : finProdIdx (finFst k) (finSnd is) = is := by
              rw [hik]; apply Fin.ext; dsimp only [finProdIdx, finFst, finSnd]
              rw [Nat.mul_comm]; exact Nat.div_add_mod is.val q
            rw [if_pos rfl, if_pos hisEq]
          | inr hs' =>
            have hisNe : finProdIdx (finFst k) s' ≠ is := by
              intro hEq; apply hs'
              have h1 := congrArg (fun z : Fin (m * q) => z.val % q) hEq
              dsimp only [finProdIdx] at h1
              rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left,
                  Nat.mod_eq_of_lt s'.isLt] at h1
              exact Fin.ext h1
            rw [if_neg hs', if_neg hisNe]
      | inr hik =>
        rw [if_neg hik]
        cases hu : O.over u (finSnd k) with
        | none => rfl
        | some s' =>
          dsimp only
          have hisNe : finProdIdx (finFst k) s' ≠ is := by
            intro hEq; apply hik
            have h1 := congrArg (fun z : Fin (m * q) => z.val / q) hEq
            dsimp only [finProdIdx] at h1
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hq,
                Nat.div_eq_of_lt s'.isLt, Nat.zero_add] at h1
            exact Fin.ext h1
          rw [if_neg hisNe])

/-- Morphisms in the pointwise tensor product operad `Alg_O(C)^⊗` (Lurie HA §3.2.4). -/
structure AlgOperadHom (O C : Operad1) (m n : Nat)
    (F : Fin m → OperadMap O C) (G : Fin n → OperadMap O C) where
  over : FinStarHom m n
  app : ∀ c : O.Color, C.Hom m n (fun i => (F i).obj c) (fun j => (G j).obj c)
  over_app : ∀ c : O.Color, C.over (app c) = over
  nat : ∀ {p q : Nat} {X : Fin p → O.Color} {Y : Fin q → O.Color} (u : O.Hom p q X Y),
    C.comp (algAppGrid app over_app Y) (algOpGrid F u) =
      C.comp (algOpGrid G u) (algAppGrid app over_app X)

/-- Commutative algebras in `C`: `CAlg(C) = Alg_{Comm}(C)`. -/
abbrev CAlgObj (C : Operad1) : Type := OperadMap commOperad C

/-- Morphisms of commutative algebras in `C` (over `finStarId 1`). -/
abbrev CAlgHom {C : Operad1} (A B : CAlgObj C) : Type :=
  { f : AlgOperadHom commOperad C 1 1 (fun _ : Fin 1 => A) (fun _ : Fin 1 => B) //
    f.over = finStarId 1 }

/-- `CM`-algebras in `C`: `Alg_{CM}(C)`. -/
abbrev AlgCMObj (C : Operad1) : Type := OperadMap cmOperad C

/-- Morphisms of `CM`-algebras in `C` (over `finStarId 1`). -/
abbrev AlgCMHom {C : Operad1} (X Y : AlgCMObj C) : Type :=
  { f : AlgOperadHom cmOperad C 1 1 (fun _ : Fin 1 => X) (fun _ : Fin 1 => Y) //
    f.over = finStarId 1 }

/-! ### Part 3: Lurie's Module Family `Mod(C)^⊗` (HA §3.3.3) -/

/-- Pair of colors `(a, m)` indexed by `Fin 2`. -/
abbrev pair2 {α : Type} (a m : α) : Fin 2 → α :=
  fun i => match i with
    | ⟨0, _⟩ => a
    | ⟨_, _⟩ => m

/-- Triple of colors `(a, a, m)` indexed by `Fin 3`. -/
abbrev triple3 {α : Type} (a m : α) : Fin 3 → α :=
  fun i => match i with
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => a
    | ⟨_, _⟩ => m

/-- An `A`-module in `C` (Lurie HA §3.3.3): an object `obj : C.Color` equipped
    with a binary action `(A, M) -> M` over `act2 : <2> -> <1>` that is unital
    and associative with respect to `A`. -/
structure ModOver (C : Operad1) (A : CAlgObj C) where
  obj : C.Color
  act : C.Hom 2 1 (pair2 (A.obj ()) obj) (fun _ => obj)
  over_act : C.over act = act2
  unit_act :
    let eUnit : C.Hom 1 2 (fun _ => obj) (pair2 (A.obj ()) obj) :=
      C.segal_mk (fun _ => some ⟨1, by omega⟩) (fun _ => obj) (pair2 (A.obj ()) obj)
        (fun j =>
          match j with
          | ⟨0, _⟩ =>
            C.comp (A.map (fun i : Fin 0 => Fin.elim0 i))
              (C.segal_mk (fun _ : Fin 1 => none) (fun _ => obj) (fun _ : Fin 0 => A.obj ())
                (fun k => Fin.elim0 k) (fun k => Fin.elim0 k))
          | ⟨1, _⟩ => C.id (fun _ => obj))
        (fun j => by
          match j with
          | ⟨0, _⟩ =>
            dsimp only; erw [C.over_comp, A.over_map, C.over_segal_mk]
            funext ⟨i, hi⟩; have h0 := Nat.lt_one_iff.1 hi; subst h0; rfl
          | ⟨1, _⟩ =>
            dsimp only; erw [C.over_id]; funext ⟨i, hi⟩; have h0 := Nat.lt_one_iff.1 hi; subst h0; rfl)
    C.comp act eUnit = C.id (fun _ => obj)
  assoc_act :
    let leftStep : C.Hom 3 2 (triple3 (A.obj ()) obj) (pair2 (A.obj ()) obj) :=
      C.segal_mk (fun i => if i.val = 2 then some ⟨1, by omega⟩ else some ⟨0, by omega⟩)
        (triple3 (A.obj ()) obj) (pair2 (A.obj ()) obj)
        (fun j =>
          match j with
          | ⟨0, _⟩ =>
            C.comp (A.map act2)
              (C.segal_mk (fun i : Fin 3 => if i.val = 0 then some ⟨0, by omega⟩ else if i.val = 1 then some ⟨1, by omega⟩ else none)
                (triple3 (A.obj ()) obj) (fun _ : Fin 2 => A.obj ())
                (fun k => match k with
                  | ⟨0, _⟩ => C.inert (triple3 (A.obj ()) obj) ⟨0, by omega⟩
                  | ⟨1, _⟩ => C.inert (triple3 (A.obj ()) obj) ⟨1, by omega⟩)
                (fun k => by
                  match k with
                  | ⟨0, _⟩ => dsimp only; erw [C.over_inert]; funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
                  | ⟨1, _⟩ => dsimp only; erw [C.over_inert]; funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl))
          | ⟨1, _⟩ => C.inert (triple3 (A.obj ()) obj) ⟨2, by omega⟩)
        (fun j => by
          match j with
          | ⟨0, _⟩ =>
            dsimp only; erw [C.over_comp, A.over_map, C.over_segal_mk]
            funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
          | ⟨1, _⟩ =>
            dsimp only; erw [C.over_inert]
            funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl)
    let rightStep : C.Hom 3 2 (triple3 (A.obj ()) obj) (pair2 (A.obj ()) obj) :=
      C.segal_mk (fun i => if i.val = 0 then some ⟨0, by omega⟩ else some ⟨1, by omega⟩)
        (triple3 (A.obj ()) obj) (pair2 (A.obj ()) obj)
        (fun j =>
          match j with
          | ⟨0, _⟩ => C.inert (triple3 (A.obj ()) obj) ⟨0, by omega⟩
          | ⟨1, _⟩ =>
            C.comp act
              (C.segal_mk (fun i : Fin 3 => if i.val = 1 then some ⟨0, by omega⟩ else if i.val = 2 then some ⟨1, by omega⟩ else none)
                (triple3 (A.obj ()) obj) (pair2 (A.obj ()) obj)
                (fun k => match k with
                  | ⟨0, _⟩ => C.inert (triple3 (A.obj ()) obj) ⟨1, by omega⟩
                  | ⟨1, _⟩ => C.inert (triple3 (A.obj ()) obj) ⟨2, by omega⟩)
                (fun k => by
                  match k with
                  | ⟨0, _⟩ => dsimp only; erw [C.over_inert]; funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
                  | ⟨1, _⟩ => dsimp only; erw [C.over_inert]; funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl)))
        (fun j => by
          match j with
          | ⟨0, _⟩ =>
            dsimp only; erw [C.over_inert]
            funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
          | ⟨1, _⟩ =>
            dsimp only; erw [C.over_comp, over_act, C.over_segal_mk]
            funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl)
    C.comp act leftStep = C.comp act rightStep

/-- Color assignment `Fin (m + 1) -> C.Color` placing `A.obj ()` at index `0`
    and `(M i).obj` at index `i + 1`. -/
abbrev prependAlg {C : Operad1} {A : CAlgObj C} {m : Nat} (M : Fin m → ModOver C A) :
    Fin (m + 1) → C.Color :=
  fun k => match k with
    | ⟨0, _⟩ => A.obj ()
    | ⟨i + 1, hi⟩ => (M ⟨i, Nat.lt_of_succ_lt_succ hi⟩).obj

/-- Single-slot action morphism `Fin (m + 1) -> Fin m` acting by `A` on slot `i₀`
    while keeping all other slots `i ≠ i₀` unchanged. -/
def slotActHom {C : Operad1} {A : CAlgObj C} {m : Nat}
    (M : Fin m → ModOver C A) (i₀ : Fin m) :
    C.Hom (m + 1) m (prependAlg M) (fun i => (M i).obj) :=
  let α : FinStarHom (m + 1) m := fun k =>
    match k with
    | ⟨0, _⟩ => some i₀
    | ⟨i + 1, hi⟩ => some ⟨i, Nat.lt_of_succ_lt_succ hi⟩
  C.segal_mk α (prependAlg M) (fun i => (M i).obj)
    (fun i =>
      if hi : i = i₀ then
        have hEq : (M i₀).obj = (M i).obj := congrArg (fun x => (M x).obj) hi.symm
        let toPair : C.Hom (m + 1) 2 (prependAlg M) (pair2 (A.obj ()) (M i₀).obj) :=
          C.segal_mk (fun k =>
            match k with
            | ⟨0, _⟩ => some ⟨0, by omega⟩
            | ⟨r + 1, hr⟩ => if ⟨r, Nat.lt_of_succ_lt_succ hr⟩ = i₀ then some ⟨1, by omega⟩ else none)
            (prependAlg M) (pair2 (A.obj ()) (M i₀).obj)
            (fun b => match b with
              | ⟨0, _⟩ => C.inert (prependAlg M) ⟨0, Nat.zero_lt_succ m⟩
              | ⟨1, _⟩ => C.inert (prependAlg M) ⟨i₀.val + 1, Nat.succ_lt_succ i₀.isLt⟩)
            (fun b => by
              match b with
              | ⟨0, _⟩ =>
                dsimp only; erw [C.over_inert]; funext ⟨k, hk⟩
                cases k with
                | zero => rfl
                | succ r =>
                  dsimp only [finStarComp, inertProj]
                  cases Decidable.em ((⟨r, Nat.lt_of_succ_lt_succ hk⟩ : Fin m) = i₀) with
                  | inl hri =>
                    rw [if_pos hri]; rfl
                  | inr hri =>
                    rw [if_neg hri]; rfl
              | ⟨1, _⟩ =>
                dsimp only; erw [C.over_inert]; funext ⟨k, hk⟩
                cases k with
                | zero => rfl
                | succ r =>
                  dsimp only [finStarComp, inertProj]
                  cases Decidable.em ((⟨r, Nat.lt_of_succ_lt_succ hk⟩ : Fin m) = i₀) with
                  | inl hri =>
                    have hkEq : (⟨r + 1, hk⟩ : Fin (m + 1)) = ⟨i₀.val + 1, Nat.succ_lt_succ i₀.isLt⟩ := by
                      apply Fin.ext; dsimp only; exact congrArg (· + 1) (congrArg Fin.val hri)
                    rw [if_pos hkEq, if_pos hri]; rfl
                  | inr hri =>
                    have hkNe : (⟨r + 1, hk⟩ : Fin (m + 1)) ≠ ⟨i₀.val + 1, Nat.succ_lt_succ i₀.isLt⟩ := by
                      intro hEq; apply hri; apply Fin.ext
                      exact Nat.succ.inj (congrArg Fin.val hEq)
                    rw [if_neg hkNe, if_neg hri])
        operadCast rfl (congrArg (fun c _ => c) hEq) (C.comp (M i₀).act toPair)
      else
        C.inert (prependAlg M) ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    (fun i => by
      cases Decidable.em (i = i₀) with
      | inl hi =>
        rw [dif_pos hi]
        have hCastOver : ∀ {Y₁ Y₂ : Fin 1 → C.Color} (hY : Y₁ = Y₂)
            (f : C.Hom (m + 1) 1 (prependAlg M) Y₁),
            C.over (operadCast rfl hY f) = C.over f := fun hY _ => by subst hY; rfl
        rw [hCastOver, C.over_comp, (M i₀).over_act, C.over_segal_mk]
        funext ⟨k, hk⟩
        cases k with
        | zero => dsimp only [finStarComp, act2, inertProj, α]; rw [if_pos hi.symm]
        | succ r =>
          dsimp only [finStarComp, act2, inertProj, α]
          cases Decidable.em ((⟨r, Nat.lt_of_succ_lt_succ hk⟩ : Fin m) = i₀) with
          | inl hri =>
            rw [if_pos hri, hi, if_pos hri]
          | inr hri =>
            rw [if_neg hri, hi, if_neg hri]
      | inr hi =>
        rw [dif_neg hi, C.over_inert]
        funext ⟨k, hk⟩
        cases k with
        | zero =>
          dsimp only [finStarComp, inertProj, α]
          rw [if_neg (fun h => by cases h), if_neg (Ne.symm hi)]
        | succ r =>
          dsimp only [finStarComp, inertProj, α]
          cases Decidable.em ((⟨r, Nat.lt_of_succ_lt_succ hk⟩ : Fin m) = i) with
          | inl hri =>
            have hkEq : (⟨r + 1, hk⟩ : Fin (m + 1)) = ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := by
              apply Fin.ext; dsimp only; exact congrArg (· + 1) (congrArg Fin.val hri)
            rw [if_pos hkEq, if_pos hri]
          | inr hri =>
            have hkNe : (⟨r + 1, hk⟩ : Fin (m + 1)) ≠ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := by
              intro hEq; apply hri; apply Fin.ext
              exact Nat.succ.inj (congrArg Fin.val hEq)
            rw [if_neg hkNe, if_neg hri])

/-- Objects of Lurie's module family `Mod(C)^⊗`. -/
abbrev ModOperadObj (C : Operad1) : Type :=
  (n : Nat) × (A : CAlgObj C) × (Fin n → ModOver C A)

/-- Morphisms in `Mod(C)^⊗` over `(α : <m> -> <n>, φ : A -> B)`:
    multimorphisms `hom : (M_1, ..., M_m) -> (N_1, ..., N_n)` over `α` that are
    separately `A`-linear along `φ` in every active slot `i₀` (with `α i₀ = some j`). -/
structure ModOperadHom {C : Operad1} {m n : Nat}
    {A B : CAlgObj C} (M : Fin m → ModOver C A) (N : Fin n → ModOver C B) where
  over : FinStarHom m n
  algHom : CAlgHom A B
  hom : C.Hom m n (fun i => (M i).obj) (fun j => (N j).obj)
  over_hom : C.over hom = over
  multilin : ∀ (i₀ : Fin m) (j : Fin n), over i₀ = some j →
    let lhs := C.comp (C.inert (fun j' => (N j').obj) j) (C.comp hom (slotActHom M i₀))
    let algM : C.Hom (m + 1) 1 (prependAlg M) (fun _ => B.obj ()) :=
      C.comp (algHom.1.app ()) (C.inert (prependAlg M) ⟨0, Nat.zero_lt_succ m⟩)
    let modM : C.Hom (m + 1) 1 (prependAlg M) (fun _ => (N j).obj) :=
      C.comp (C.inert (fun j' => (N j').obj) j)
        (C.comp hom
          (C.segal_mk (fun k => match k with | ⟨0, _⟩ => none | ⟨i + 1, hi⟩ => some ⟨i, Nat.lt_of_succ_lt_succ hi⟩)
            (prependAlg M) (fun i => (M i).obj)
            (fun i => C.inert (prependAlg M) ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
            (fun i => by
              erw [C.over_inert]; funext ⟨k, hk⟩
              cases k with
              | zero => rfl
              | succ r =>
                dsimp only [finStarComp, inertProj]
                cases Decidable.em ((⟨r, Nat.lt_of_succ_lt_succ hk⟩ : Fin m) = i) with
                | inl hri =>
                  have hkEq : (⟨r + 1, hk⟩ : Fin (m + 1)) = ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := by
                    apply Fin.ext; dsimp only; exact congrArg (· + 1) (congrArg Fin.val hri)
                  rw [if_pos hkEq, if_pos hri]
                | inr hri =>
                  have hkNe : (⟨r + 1, hk⟩ : Fin (m + 1)) ≠ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := by
                    intro hEq; apply hri; apply Fin.ext
                    exact Nat.succ.inj (congrArg Fin.val hEq)
                  rw [if_neg hkNe, if_neg hri])))
    let toPair : C.Hom (m + 1) 2 (prependAlg M) (pair2 (B.obj ()) (N j).obj) :=
      C.segal_mk (fun k => match k with
        | ⟨0, _⟩ => some ⟨0, by omega⟩
        | ⟨r + 1, hr⟩ => match over ⟨r, Nat.lt_of_succ_lt_succ hr⟩ with
          | some j' => if j' = j then some ⟨1, by omega⟩ else none
          | none => none)
        (prependAlg M) (pair2 (B.obj ()) (N j).obj)
        (fun b => match b with | ⟨0, _⟩ => algM | ⟨1, _⟩ => modM)
        (fun b => by
          match b with
          | ⟨0, _⟩ =>
            dsimp only [algM]
            erw [C.over_comp, algHom.1.over_app (), algHom.2, C.over_inert]
            funext ⟨k, hk⟩
            cases k with
            | zero => rfl
            | succ r =>
              dsimp only [finStarComp, finStarId, inertProj]
              cases over ⟨r, Nat.lt_of_succ_lt_succ hk⟩ with
              | none => rfl
              | some j' =>
                dsimp only
                rw [if_neg (fun h => Nat.succ_ne_zero r (congrArg Fin.val h))]
                cases Decidable.em (j' = j) with
                | inl hj' => rw [if_pos hj']; rfl
                | inr hj' => rw [if_neg hj']
          | ⟨1, _⟩ =>
            dsimp only [modM]
            erw [C.over_comp, C.over_comp, C.over_inert, over_hom, C.over_segal_mk]
            funext ⟨k, hk⟩
            cases k with
            | zero => rfl
            | succ r =>
              dsimp only [finStarComp, inertProj]
              cases over ⟨r, Nat.lt_of_succ_lt_succ hk⟩ with
              | none => rfl
              | some j' =>
                dsimp only
                cases Decidable.em (j' = j) with
                | inl hj' => rw [if_pos hj', if_pos hj']; rfl
                | inr hj' => rw [if_neg hj', if_neg hj'])
    lhs = C.comp (N j).act toPair

/-- Objects of the underlying module category `Mod(C)`: pairs `(A, M)`. -/
abbrev ModUnderlyingObj (C : Operad1) : Type :=
  (A : CAlgObj C) × ModOver C A

/-- Morphisms in the underlying module category `Mod(C)` (over `finStarId 1`). -/
def ModUnderlyingHom {C : Operad1} (X Y : ModUnderlyingObj C) : Type :=
  { f : ModOperadHom (fun _ : Fin 1 => X.2) (fun _ : Fin 1 => Y.2) //
    f.over = finStarId 1 }

/-! ### Part 4: Concrete Witness (`F2MultiHom` and Dual Numbers `F_2[x]/(x^2)`) -/

/-- Update the `i`-th input vector in a tuple of `F_2`-vectors. -/
def updateVec {m : Nat} {X : Fin m → Nat}
    (v : ∀ i : Fin m, Fin (X i) → Bool) (i : Fin m) (u : Fin (X i) → Bool) :
    ∀ k : Fin m, Fin (X k) → Bool :=
  fun k => if h : k = i then h ▸ u else v k

/-- Multilinear map over `F_2` lying over `α : <m> -> <n>` from `F_2^{X i}` to `F_2^{Y j}`. -/
structure F2MultiHom (m n : Nat) (X : Fin m → Nat) (Y : Fin n → Nat) where
  over : FinStarHom m n
  eval : ∀ j : Fin n, (∀ i : Fin m, Fin (X i) → Bool) → (Fin (Y j) → Bool)
  depends_only : ∀ (j : Fin n) (v w : ∀ i : Fin m, Fin (X i) → Bool),
    (∀ i : Fin m, over i = some j → v i = w i) → eval j v = eval j w
  map_zero_slot : ∀ (j : Fin n) (i : Fin m), over i = some j →
    ∀ (v : ∀ k : Fin m, Fin (X k) → Bool) (r : Fin (Y j)),
      eval j (updateVec v i (fun _ => false)) r = false
  map_add_slot : ∀ (j : Fin n) (i : Fin m), over i = some j →
    ∀ (v : ∀ k : Fin m, Fin (X k) → Bool) (u₁ u₂ : Fin (X i) → Bool) (r : Fin (Y j)),
      eval j (updateVec v i (fun t => xor (u₁ t) (u₂ t))) r =
        xor (eval j (updateVec v i u₁) r) (eval j (updateVec v i u₂) r)

/-- An `F_2`-bilinear map `A × A -> A` on `A = F_2[x]/(x^2)` that fails `A`-bilinearity. -/
def dualNumSepEval :
    ∀ _ : Fin 1, (∀ _ : Fin 2, Fin 2 → Bool) → (Fin 2 → Bool) :=
  fun _ v r =>
    if r.val = 0 then
      and (v ⟨0, by omega⟩ ⟨0, by omega⟩) (v ⟨1, by omega⟩ ⟨1, by omega⟩)
    else false

/-- Main theorem answering MathOverflow #416149 (*Two models for the tensor product of modules*):
    (1) For every symmetric 1-operad `C : Operad1`, the pointwise algebra operads
        `CAlg(C)^⊗` (`Operad1On (CAlgObj C) (AlgOperadHom commOperad C)`) and
        `Alg_{CM}(C)^⊗` (`Operad1On (AlgCMObj C) (AlgOperadHom cmOperad C)`),
        the forgetful operad map `forgetOp` (precomposition with `commToCM`),
        the diagonal approximation `diagFun : Fin_* × CAlg(C) -> CAlg(C)^⊗` (HA 2.4.3.6),
        Lurie's module family `Mod(C)^⊗ -> Fin_* × CAlg(C)` (HA §3.3.3), and the
        comparison functor `modToAlgCM : Mod(C)^⊗ -> Alg_{CM}(C)^⊗` satisfy:
        (a) the square commutes strictly and is a Cartesian (pullback) square of categories;
        (b) `Mod(C)^⊗` is canonically isomorphic (`CatIso`) to the explicit pullback
            `(Fin_* × CAlg(C)) ×_{CAlg(C)^⊗} Alg_{CM}(C)^⊗`;
        (c) on the fiber over `<1> ∈ Fin_*`, `Mod(C) ≅ Alg_{CM}(C)`.
    (2) Concrete non-vacuous instantiation: `F2MultiHom` forms a genuine `Operad1`
        admitting the dual-numbers commutative algebra `A = F_2[x]/(x^2)` and its
        regular module `A`, on which `dualNumSepEval` defines a valid `F_2`-bilinear
        morphism over `act2 : <2> -> <1>` that does NOT lift to a morphism in
        `Mod(f2Op)^⊗` over `(act2, id A)`, strictly separating the pointwise tensor
        product `A ⊗_{F_2} A` from the relative tensor product `A ⊗_A A`. -/
theorem main :
    (∀ (C : Operad1),
      ∃ (calgOp : Operad1On (CAlgObj C) (AlgOperadHom commOperad C))
        (algCMOp : Operad1On (AlgCMObj C) (AlgOperadHom cmOperad C))
        (calgCat : CatOn (CAlgObj C) CAlgHom)
        (algCMCat : CatOn (AlgCMObj C) AlgCMHom)
        (modCat : CatOn (ModOperadObj C) (fun X Y => ModOperadHom X.2.2 Y.2.2))
        (modUnderCat : CatOn (ModUnderlyingObj C) ModUnderlyingHom)
        (forgetOp : OperadMap algCMOp.toOperad1 calgOp.toOperad1)
        (diagFun : Functor (prodCat finStarCat calgCat.toCat) (operadCat calgOp.toOperad1))
        (modProj : Functor modCat.toCat (prodCat finStarCat calgCat.toCat))
        (modToAlgCM : Functor modCat.toCat (operadCat algCMOp.toOperad1)),
        (∀ X, forgetOp.obj X = X.comp commToCM) ∧
        (∀ X, modProj.obj X = (X.1, X.2.1)) ∧
        (∀ p, diagFun.obj p = ⟨p.1, fun _ => p.2⟩) ∧
        IsCatPullback modProj modToAlgCM diagFun (operadMapFunctor forgetOp) ∧
        Nonempty (CatIso modCat.toCat (pullbackCat diagFun (operadMapFunctor forgetOp))) ∧
        Nonempty (CatIso modUnderCat.toCat algCMCat.toCat)) ∧
    (∃ (f2Op : Operad1On Nat F2MultiHom)
      (A : CAlgObj f2Op.toOperad1)
      (M : ModOver f2Op.toOperad1 A)
      (hA : A.obj () = 2)
      (hM : M.obj = 2),
      ∃ (f : F2MultiHom 2 1 (fun _ => 2) (fun _ => 2)),
        f.over = act2 ∧
        f.eval = dualNumSepEval ∧
        ∀ (φ : ModOperadHom (C := f2Op.toOperad1) (A := A) (B := A)
              (fun _ : Fin 2 => M) (fun _ : Fin 1 => M)),
          φ.over = act2 →
          φ.algHom.1.app () = f2Op.id (fun _ : Fin 1 => A.obj ()) →
          φ.hom ≠ operadCast (C := f2Op.toOperad1)
            (funext fun _ => hM.symm) (funext fun _ => hM.symm) f) := by
  sorry

end OMA.S_mo_416149
