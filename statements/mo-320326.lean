import Mathlib.Logic.Equiv.Defs

/-!
# Problem mo-320326: Characterizing Injective Objects in the Category of G-Equivariant Sheaves

Source: https://mathoverflow.net/questions/320326/could-we-characterize-injective-objects-in-the-category-of-g-equivariant-sheaves

Let `Sh_G(X)` be the category of `G`-equivariant sheaves of `k`-vector spaces on a space `X`,
with exact forgetful functor `For : Sh_G(X) → Sh(X)`. For a discrete group `G`, `For` admits
both a monomorphism-preserving left adjoint `Ind_G` (induction `⨁_{g ∈ G} g*`) and a right
adjoint `Coind_G` (coinduction `∏_{g ∈ G} g*`) whose unit `η_I : I ↪ Coind_G(For(I))` is a
monomorphism.

This formalization establishes:
1. **Exact Necessary & Sufficient Characterization**: In any bi-adjunction `Ind ⊣ For ⊣ Coind`
   where `For` and `Ind` preserve monomorphisms and the unit `η_I : I → Coind(For(I))` is a
   monomorphism, an object `I` is injective in `E` if and only if:
   - `For(I)` is injective in `C`, AND
   - the unit monomorphism `η_I : I ↪ Coind(For(I))` admits a retraction in `E`.
   Equivalently, `I` is a retract in `E` of `Coind(J)` for some injective object `J` of `C`.
2. **Positive Witness (Char 3, Maschke Splitting on `FinRep_{ℤ/2}(𝔽₃)`)**: On finite-dimensional
   `ℤ/2ℤ`-equivariant sheaves over a point with coefficients in `𝔽₃` (`|ℤ/2ℤ| = 2 ∈ 𝔽₃ˣ`),
   `Ind ⊣ For ⊣ Coind` satisfies all hypotheses, every object of `FinVect(𝔽₃)` is injective,
   every object of `FinRep_{ℤ/2}(𝔽₃)` admits an equivariant Maschke retraction of `η`, and in
   particular the non-trivial sign sheaf `(𝔽₃, -id)` (`act ≠ id`) is injective.
3. **Positive Witness in Char 2 (`Coind(𝔽₂)`)**: Over `𝔽₂`, `Coind(𝔽₂)` (the 2-dimensional
   regular `ℤ/2ℤ`-equivariant sheaf) is injective in `FinRep_{ℤ/2}(𝔽₂)`.
4. **Negative Separation Witness (Char 2, Necessity of Equivariant Retraction)**: Over `𝔽₂`
   (`|ℤ/2ℤ| = 2 = 0`), the trivial 1-dimensional equivariant sheaf `(𝔽₂, id)` has an injective
   underlying sheaf `𝔽₂` in `FinVect(𝔽₂)`, yet `η : (𝔽₂, id) ↪ Coind(𝔽₂)` admits no
   `ℤ/2ℤ`-equivariant retraction, and `(𝔽₂, id)` is NOT injective in `FinRep_{ℤ/2}(𝔽₂)`.
-/

namespace OMA.S_mo_320326

/-- A locally small category (objects in `Type`, hom-sets in `Type`). -/
structure Cat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- A covariant functor between categories. -/
structure Functor (C D : Cat) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- An adjunction `L ⊣ R` with `L : D → C` and `R : C → D`. -/
structure Adjunction {C D : Cat} (L : Functor D C) (R : Functor C D) where
  unit : ∀ B, D.Hom B (R.obj (L.obj B))
  counit : ∀ A, C.Hom (L.obj (R.obj A)) A
  unit_nat : ∀ {B₁ B₂} (u : D.Hom B₁ B₂),
    D.comp (R.map (L.map u)) (unit B₁) = D.comp (unit B₂) u
  counit_nat : ∀ {A₁ A₂} (u : C.Hom A₁ A₂),
    C.comp (counit A₂) (L.map (R.map u)) = C.comp u (counit A₁)
  left_triangle : ∀ B,
    C.comp (counit (L.obj B)) (L.map (unit B)) = C.id (L.obj B)
  right_triangle : ∀ A,
    D.comp (R.map (counit A)) (unit (R.obj A)) = D.id (R.obj A)

/-- Categorical monomorphism: left-cancellable morphism. -/
def IsMono (C : Cat) {X Y : C.Obj} (m : C.Hom X Y) : Prop :=
  ∀ {Z : C.Obj} (u v : C.Hom Z X), C.comp m u = C.comp m v → u = v

/-- A functor preserves monomorphisms. -/
def PreservesMono {C D : Cat} (F : Functor C D) : Prop :=
  ∀ {X Y : C.Obj} (m : C.Hom X Y), IsMono C m → IsMono D (F.map m)

/-- Categorical injectivity: every morphism out of the domain of a monomorphism extends. -/
def Injective (C : Cat) (I : C.Obj) : Prop :=
  ∀ {A B : C.Obj} (m : C.Hom A B), IsMono C m →
    ∀ ψ : C.Hom A I, ∃ χ : C.Hom B I, C.comp χ m = ψ

/-- A morphism `m : X → Y` admits a retraction `r : Y → X` (`r ∘ m = id_X`). -/
def Retracts (C : Cat) {X Y : C.Obj} (m : C.Hom X Y) : Prop :=
  ∃ r : C.Hom Y X, C.comp r m = C.id X

/-- `X` is a retract of `Y` in `C`. -/
def IsRetractOf (C : Cat) (X Y : C.Obj) : Prop :=
  ∃ (i : C.Hom X Y) (r : C.Hom Y X), C.comp r i = C.id X

/-- An exact bi-adjunction `Ind ⊣ For ⊣ Coind` (modeling discrete `G`-equivariant sheaves
`For : Sh_G(X) → Sh(X)` with induction and coinduction). -/
structure ExactBiAdjunction (E C : Cat) where
  For : Functor E C
  Ind : Functor C E
  Coind : Functor C E
  adjL : Adjunction Ind For
  adjR : Adjunction For Coind
  For_mono : PreservesMono For
  Ind_mono : PreservesMono Ind
  unitR_mono : ∀ I : E.Obj, IsMono E (adjR.unit I)

/-! ### Concrete Finite-Field Models (`𝔽₂` and `𝔽₃`) and `ℤ/2ℤ`-Equivariant Sheaves over a Point -/

/-- A field with decidable equality. -/
structure FieldData where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  decEq : DecidableEq Carrier
  zero_ne_one : zero ≠ one
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_comm : ∀ a b, add a b = add b a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one

/-- The field `𝔽₂` on `Bool` (`false = 0`, `true = 1`). -/
def fieldF2 : FieldData where
  Carrier := Bool
  zero := false
  one := true
  add := fun a b => match a with | false => b | true => !b
  neg := fun a => a
  mul := fun a b => match a with | false => false | true => b
  inv := fun a => a
  decEq := inferInstance
  zero_ne_one := by decide
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  zero_add := by intro a; rfl
  add_zero := by intro a; cases a <;> rfl
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  add_neg := by intro a; cases a <;> rfl
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_mul := by intro a; rfl
  mul_one := by intro a; cases a <;> rfl
  mul_comm := by intro a b; cases a <;> cases b <;> rfl
  left_distrib := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  mul_inv := by intro a ha; cases a; exact absurd rfl ha; rfl

/-- Elements of the field `𝔽₃`. -/
inductive F3 : Type
  | z0 | z1 | z2
  deriving DecidableEq

/-- Addition on `𝔽₃`. -/
def f3Add : F3 → F3 → F3
  | .z0, b => b
  | a, .z0 => a
  | .z1, .z1 => .z2
  | .z1, .z2 => .z0
  | .z2, .z1 => .z0
  | .z2, .z2 => .z1

/-- Negation on `𝔽₃`. -/
def f3Neg : F3 → F3
  | .z0 => .z0
  | .z1 => .z2
  | .z2 => .z1

/-- Multiplication on `𝔽₃`. -/
def f3Mul : F3 → F3 → F3
  | .z0, _ => .z0
  | _, .z0 => .z0
  | .z1, b => b
  | a, .z1 => a
  | .z2, .z2 => .z1

/-- The field `𝔽₃` (where `2 = z2` is invertible with `2⁻¹ = 2`). -/
def fieldF3 : FieldData where
  Carrier := F3
  zero := .z0
  one := .z1
  add := f3Add
  neg := f3Neg
  mul := f3Mul
  inv := fun a => a
  decEq := inferInstance
  zero_ne_one := by decide
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  zero_add := by intro a; cases a <;> rfl
  add_zero := by intro a; cases a <;> rfl
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  add_neg := by intro a; cases a <;> rfl
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_mul := by intro a; cases a <;> rfl
  mul_one := by intro a; cases a <;> rfl
  mul_comm := by intro a b; cases a <;> cases b <;> rfl
  left_distrib := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  mul_inv := by intro a ha; cases a; exact absurd rfl ha; rfl; rfl

/-- Pointwise addition of vectors in `k^n`. -/
def vecAdd (k : FieldData) {n : Nat} (u v : Fin n → k.Carrier) : Fin n → k.Carrier :=
  fun i => k.add (u i) (v i)

/-- Pointwise scalar multiplication of vectors in `k^n`. -/
def vecSmul (k : FieldData) {n : Nat} (c : k.Carrier) (u : Fin n → k.Carrier) : Fin n → k.Carrier :=
  fun i => k.mul c (u i)

/-- A `k`-linear map `k^n → k^m`. -/
structure LinMap (k : FieldData) (n m : Nat) where
  toFun : (Fin n → k.Carrier) → (Fin m → k.Carrier)
  map_add : ∀ u v, toFun (vecAdd k u v) = vecAdd k (toFun u) (toFun v)
  map_smul : ∀ c u, toFun (vecSmul k c u) = vecSmul k c (toFun u)

/-- The category `FinVect(k)` of finite-dimensional sheaves of `k`-vector spaces on a point. -/
def finVectCat (k : FieldData) : Cat where
  Obj := Nat
  Hom := LinMap k
  id := fun _ => {
    toFun := fun v => v
    map_add := by intro _ _; rfl
    map_smul := by intro _ _; rfl
  }
  comp := fun g f => {
    toFun := fun v => g.toFun (f.toFun v)
    map_add := by intro u v; rw [f.map_add, g.map_add]
    map_smul := by intro c u; rw [f.map_smul, g.map_smul]
  }
  id_comp := by intro _ _ f; cases f; rfl
  comp_id := by intro _ _ f; cases f; rfl
  comp_assoc := by intro _ _ _ _ _ _ _; rfl

/-- A finite-dimensional `ℤ/2ℤ`-equivariant sheaf of `k`-vector spaces over a point
(`(k^n, θ)` where `θ : k^n → k^n` is a `k`-linear involution `θ ∘ θ = id`). -/
structure Z2Rep (k : FieldData) where
  dim : Nat
  act : LinMap k dim dim
  act_sq : ∀ v, act.toFun (act.toFun v) = v

/-- A `ℤ/2ℤ`-equivariant `k`-linear morphism. -/
structure Z2RepHom (k : FieldData) (X Y : Z2Rep k) where
  lin : LinMap k X.dim Y.dim
  equivar : ∀ v, lin.toFun (X.act.toFun v) = Y.act.toFun (lin.toFun v)

/-- The category `FinRep_{ℤ/2}(k)` of finite-dimensional `ℤ/2ℤ`-equivariant sheaves on a point. -/
def finRepZ2Cat (k : FieldData) : Cat where
  Obj := Z2Rep k
  Hom := Z2RepHom k
  id := fun X => {
    lin := (finVectCat k).id X.dim
    equivar := by intro _; rfl
  }
  comp := fun g f => {
    lin := (finVectCat k).comp g.lin f.lin
    equivar := by intro v; exact (congrArg g.lin.toFun (f.equivar v)).trans (g.equivar (f.lin.toFun v))
  }
  id_comp := by intro _ _ f; cases f with | mk l e => cases l; rfl
  comp_id := by intro _ _ f; cases f with | mk l e => cases l; rfl
  comp_assoc := by intro _ _ _ _ _ _ _; rfl

/-- Forgetful functor `For : FinRep_{ℤ/2}(k) → FinVect(k)`. -/
def z2For (k : FieldData) : Functor (finRepZ2Cat k) (finVectCat k) where
  obj := fun X => X.dim
  map := fun f => f.lin
  map_id := by intro _; rfl
  map_comp := by intro _ _ _ _ _; rfl

/-- Helper: swap the two halves of `k^{n+n}`. -/
def swapVec (k : FieldData) (n : Nat) (v : Fin (n + n) → k.Carrier) : Fin (n + n) → k.Carrier :=
  fun i =>
    if h : i.1 < n then
      v ⟨i.1 + n, Nat.add_lt_add_right h n⟩
    else
      v ⟨i.1 - n, Nat.lt_of_lt_of_le (Nat.sub_lt_right_of_lt_add (Nat.le_of_not_lt h) i.2)
        (Nat.le_add_right n n)⟩

/-- Regular (coinduced / induced) `ℤ/2ℤ`-equivariant sheaf `Coind(k^n) = (k^{n+n}, swap)`. -/
def z2CoindObj (k : FieldData) (n : Nat) : Z2Rep k where
  dim := n + n
  act := {
    toFun := swapVec k n
    map_add := by
      intro u v
      funext i
      unfold swapVec vecAdd
      by_cases h : i.1 < n <;> simp [h]
    map_smul := by
      intro c u
      funext i
      unfold swapVec vecSmul
      by_cases h : i.1 < n <;> simp [h]
  }
  act_sq := by
    intro v
    funext i
    unfold swapVec
    by_cases h : i.1 < n
    · have h2 : ¬ i.1 + n < n := Nat.not_lt.mpr (Nat.le_add_left n i.1)
      simp only [h, ↓reduceDIte, h2]
      exact congrArg v (Fin.ext (Nat.add_sub_cancel i.1 n))
    · have hge : n ≤ i.1 := Nat.le_of_not_lt h
      have h2 : i.1 - n < n := Nat.sub_lt_right_of_lt_add hge i.2
      simp only [h, ↓reduceDIte, h2]
      exact congrArg v (Fin.ext (Nat.sub_add_cancel hge))

/-- Trivial 1-dimensional `ℤ/2ℤ`-equivariant sheaf `(k, id)`. -/
def trivRep (k : FieldData) : Z2Rep k where
  dim := 1
  act := (finVectCat k).id (1 : Nat)
  act_sq := by intro _; rfl

/-- Non-trivial 1-dimensional sign `ℤ/2ℤ`-equivariant sheaf `(𝔽₃, -id)`. -/
def signRepF3 : Z2Rep fieldF3 where
  dim := 1
  act := {
    toFun := fun v i => f3Neg (v i)
    map_add := by
      intro u v
      funext i
      change f3Neg (f3Add (u i) (v i)) = f3Add (f3Neg (u i)) (f3Neg (v i))
      cases u i <;> cases v i <;> rfl
    map_smul := by
      intro c u
      funext i
      change f3Neg (f3Mul c (u i)) = f3Mul c (f3Neg (u i))
      cases c <;> cases u i <;> rfl
  }
  act_sq := by
    intro v
    funext i
    change f3Neg (f3Neg (v i)) = v i
    cases v i <;> rfl

/-- Main theorem for mo-320326:
1. **Exact Necessary & Sufficient Characterization**: In any `ExactBiAdjunction E C`
   (`Ind ⊣ For ⊣ Coind` with mono-preserving `For`, `Ind` and mono unit `η`), an object `I : E.Obj`
   is injective in `E` if and only if `For(I)` is injective in `C` AND `η_I : I ↪ Coind(For(I))`
   admits a retraction in `E`; equivalently, if and only if `I` is a retract in `E` of `Coind(J)`
   for some injective object `J` of `C`.
2. **Positive Witness in Char 3 (`𝔽₃`, `|ℤ/2ℤ| = 2 ∈ 𝔽₃ˣ`)**: `z2For fieldF3` extends to an
   `ExactBiAdjunction`, every object of `FinVect(𝔽₃)` is injective, every object of
   `FinRep_{ℤ/2}(𝔽₃)` is injective, and the non-trivial sign sheaf `signRepF3`
   (`act ≠ id`) is injective in `FinRep_{ℤ/2}(𝔽₃)`.
3. **Positive Witness in Char 2 (`Coind(𝔽₂)`)**: `z2For fieldF2` extends to an
   `ExactBiAdjunction`, every object of `FinVect(𝔽₂)` is injective, and the coinduced regular
   sheaf `z2CoindObj fieldF2 1` is injective in `FinRep_{ℤ/2}(𝔽₂)`.
4. **Negative Separation Witness in Char 2 (`(𝔽₂, id)`)**: The trivial 1-dimensional equivariant
   sheaf `trivRep fieldF2` has an injective underlying sheaf `(z2For fieldF2).obj (trivRep fieldF2)`
   in `FinVect(𝔽₂)`, yet for any `ExactBiAdjunction` extending `z2For fieldF2` whose `Coind` sends
   `1` to `z2CoindObj fieldF2 1`, its unit does not retract — and `trivRep fieldF2` is NOT injective
   in `FinRep_{ℤ/2}(𝔽₂)`. -/
theorem main :
    (∀ {E C : Cat} (B : ExactBiAdjunction E C) (I : E.Obj),
      (Injective E I ↔ (Injective C (B.For.obj I) ∧ Retracts E (B.adjR.unit I))) ∧
      (Injective E I ↔ ∃ J : C.Obj, Injective C J ∧ IsRetractOf E I (B.Coind.obj J))) ∧
    ((∃ B : ExactBiAdjunction (finRepZ2Cat fieldF3) (finVectCat fieldF3), B.For = z2For fieldF3) ∧
      (∀ n : Nat, Injective (finVectCat fieldF3) n) ∧
      (∀ X : Z2Rep fieldF3, Injective (finRepZ2Cat fieldF3) X) ∧
      (signRepF3.act ≠ (finVectCat fieldF3).id (1 : Nat) ∧ Injective (finRepZ2Cat fieldF3) signRepF3)) ∧
    ((∃ B : ExactBiAdjunction (finRepZ2Cat fieldF2) (finVectCat fieldF2), B.For = z2For fieldF2) ∧
      (∀ n : Nat, Injective (finVectCat fieldF2) n) ∧
      Injective (finRepZ2Cat fieldF2) (z2CoindObj fieldF2 1)) ∧
    (Injective (finVectCat fieldF2) ((z2For fieldF2).obj (trivRep fieldF2)) ∧
      (∀ B : ExactBiAdjunction (finRepZ2Cat fieldF2) (finVectCat fieldF2),
        B.For = z2For fieldF2 → ¬ Retracts (finRepZ2Cat fieldF2) (B.adjR.unit (trivRep fieldF2))) ∧
      ¬ Injective (finRepZ2Cat fieldF2) (trivRep fieldF2)) := by
  sorry

end OMA.S_mo_320326
