import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_483186

/-!
# MathOverflow 483186: Natural transformation and Hochschild cohomology

Căldăraru's lecture notes (*Derived categories of sheaves: a skimming*, arXiv:math/0501094)
explain that to realize the slogan *"Hochschild cohomology is natural transformations of the
identity functor"*, one must pass from the triangulated derived category `D^b(Coh(E))` to a
**dg enhancement**: for an elliptic curve `E`, `HH²(E) ≅ H¹(E, T_E) ≅ C` is nonzero, whereas
every natural transformation `Id → Id[2]` on `D^b(Coh(E))` vanishes because `Ext²(F, F) = 0`
for every coherent sheaf `F` and every object splits into its cohomology sheaves.

We formalize the complete algebraic explanation in four parts:
1. **Derived/homotopy-category vanishing theorem (Căldăraru's argument)**:
   In any `Z`-shifted additive category `C` with a heart `Heart` of cohomological dimension `≤ 1`
   (`Hom(F, F[2]) = 0` for all `F ∈ Heart`) in which every object splits into a finite direct sum
   of shifted heart objects, every natural transformation `η : Id_C ⇒ [2]` is identically zero.
2. **DG-category / Hochschild cochain complex & why the argument fails**:
   For any `Z`-graded dg-algebra `A` (a 1-object dg-category), we construct the genuine dg
   Hochschild cochain complex `CC•(A)` with total differential `D = d_int + b_Hoch`, prove
   `D₂ ∘ D₁ = 0`, define `HH²(A) = Z²(CC(A)) / B²(CC(A))` and the canonical forgetful map
   `ev₀ : HH²(A) → H²(A)` extracting the objectwise degree-2 component `[φ₀]` (which lands in
   the graded center `Z(H•(A))²`, with `φ₁` witnessing centrality up to homotopy).
   Whenever `H²(A) = 0`, `ev₀` vanishes identically — yet `ker(ev₀)` contains all pure 2-cochain
   classes `[0, 0, φ₂]`, which are invisible to the homotopy category `H⁰`.
3. **Explicit non-degenerate dg witnesses (`A² = 0` yet `HH²(A) ≠ 0`, plus sharp contrast `HH²(Z) = 0`)**:
   - On the dual-number dg-algebra `Z[ε]/(ε²)` concentrated in degree `0`, `A² = 0` (so `H²(A) = 0`
     and `ev₀ = 0` identically), yet the pure 2-cochain `(0, 0, φ₂)` with `φ₂(ε, ε) = 1` defines
     a nonzero class in `HH²(Z[ε]/(ε²))` lying in `ker(ev₀)`.
   - On `Z` concentrated in degree `0`, every dg Hochschild 2-cocycle is a coboundary (`HH²(Z) = 0`).
4. **Non-degenerate positive and negative witnesses for the shifted-additive vanishing theorem**:
   - Positive witness: a shifted-additive category with nonzero degree-1 morphisms (`Ext¹ ≠ 0`),
     `Ext² = 0`, and cohomology splitting, where `Nat(Id, [2]) = 0`.
   - Negative witness: a shifted-additive category with `Ext² ≠ 0` carrying an explicit nonzero
     natural transformation `η : Id ⇒ [2]`.
-/

/-! ## 1. Shifted additive categories and degree-2 natural transformations -/

/-- A `Z`-shifted additive category (minimal axioms capturing `D^b(A)` with shift `[n]`). -/
structure ShiftedAddCat where
  Obj : Type
  Hom : Obj → Obj → Type
  zero : ∀ X Y, Hom X Y
  add : ∀ {X Y}, Hom X Y → Hom X Y → Hom X Y
  neg : ∀ {X Y}, Hom X Y → Hom X Y
  add_assoc : ∀ {X Y} (f g h : Hom X Y), add (add f g) h = add f (add g h)
  zero_add : ∀ {X Y} (f : Hom X Y), add (zero X Y) f = f
  add_comm : ∀ {X Y} (f g : Hom X Y), add f g = add g f
  add_left_neg : ∀ {X Y} (f : Hom X Y), add (neg f) f = zero X Y
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_zero_left : ∀ {X Y Z} (f : Hom X Y), comp (zero Y Z) f = zero X Z
  comp_zero_right : ∀ {X Y Z} (g : Hom Y Z), comp g (zero X Y) = zero X Z
  comp_add_left : ∀ {X Y Z} (g₁ g₂ : Hom Y Z) (f : Hom X Y),
    comp (add g₁ g₂) f = add (comp g₁ f) (comp g₂ f)
  comp_add_right : ∀ {X Y Z} (g : Hom Y Z) (f₁ f₂ : Hom X Y),
    comp g (add f₁ f₂) = add (comp g f₁) (comp g f₂)
  shift : Int → Obj → Obj
  shiftHom : ∀ (n : Int) {X Y}, Hom X Y → Hom (shift n X) (shift n Y)
  shiftHom_id : ∀ (n : Int) (X : Obj), shiftHom n (id X) = id (shift n X)
  shiftHom_comp : ∀ (n : Int) {X Y Z} (g : Hom Y Z) (f : Hom X Y),
    shiftHom n (comp g f) = comp (shiftHom n g) (shiftHom n f)
  shiftHom_zero : ∀ (n : Int) (X Y : Obj), shiftHom n (zero X Y) = zero (shift n X) (shift n Y)
  /-- Shift `[n]` is an equivalence on hom-sets, so `Hom(F, F[2]) = 0` implies `Hom(F[n], (F[n])[2]) = 0`. -/
  shift_vanish2 : ∀ (n : Int) (F : Obj),
    (∀ f : Hom F (shift 2 F), f = zero F (shift 2 F)) →
    ∀ g : Hom (shift n F) (shift 2 (shift n F)), g = zero (shift n F) (shift 2 (shift n F))

/-- Finite sum of morphisms in `Hom X Y`. -/
def homSum (C : ShiftedAddCat) {X Y : C.Obj} : List (C.Hom X Y) → C.Hom X Y
  | [] => C.zero X Y
  | f :: fs => C.add f (homSum C fs)

/-- A finite biproduct decomposition of `X` into shifted objects of `Heart`. -/
structure HeartSplitting (C : ShiftedAddCat) (Heart : C.Obj → Prop) (X : C.Obj) where
  summands : List (Int × C.Obj)
  inHeart : ∀ i : Fin summands.length, Heart (summands.get i).2
  inc : ∀ i : Fin summands.length, C.Hom (C.shift (summands.get i).1 (summands.get i).2) X
  proj : ∀ i : Fin summands.length, C.Hom X (C.shift (summands.get i).1 (summands.get i).2)
  decomp : homSum C (List.ofFn (fun i => C.comp (inc i) (proj i))) = C.id X

/-- A natural transformation `η : Id_C ⇒ [2]` on a shifted additive category `C`. -/
structure NatShift2 (C : ShiftedAddCat) where
  comp : ∀ X : C.Obj, C.Hom X (C.shift 2 X)
  naturality : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    C.comp (comp Y) f = C.comp (C.shiftHom 2 f) (comp X)

/-! ## 2. `Z`-graded dg-algebras (1-object dg-categories) and Hochschild cohomology `HH²` -/

/-- A `Z`-graded differential graded algebra over `Z` (total-space presentation). -/
structure DGAlg where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero
  one : Carrier
  mul : Carrier → Carrier → Carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  add_mul : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  d : Carrier → Carrier
  d_add : ∀ a b, d (add a b) = add (d a) (d b)
  d_d : ∀ a, d (d a) = zero
  isDeg : Int → Carrier → Prop
  isDeg_zero : ∀ p, isDeg p zero
  isDeg_add : ∀ p a b, isDeg p a → isDeg p b → isDeg p (add a b)
  isDeg_neg : ∀ p a, isDeg p a → isDeg p (neg a)
  isDeg_one : isDeg 0 one
  isDeg_mul : ∀ p q a b, isDeg p a → isDeg q b → isDeg (p + q) (mul a b)
  isDeg_d : ∀ p a, isDeg p a → isDeg (p + 1) (d a)
  /-- Graded Leibniz rule: `d(a · b) = d(a) · b + (-1)^p a · d(b)` for `a ∈ A^p`. -/
  leibniz : ∀ p a b, isDeg p a →
    d (mul a b) = add (mul (d a) b) (if p % 2 == 0 then mul a (d b) else neg (mul a (d b)))

/-- Sign twist `(-1)^p · x` in a dg-algebra `A`. -/
def negIfOdd (A : DGAlg) (p : Int) (x : A.Carrier) : A.Carrier :=
  if p % 2 == 0 then x else A.neg x

/-- Subtraction `a - b` in a dg-algebra `A`. -/
def dgaSub (A : DGAlg) (a b : A.Carrier) : A.Carrier :=
  A.add a (A.neg b)

/-- Degree-1 dg Hochschild cochain `ψ = (ψ₀, ψ₁) ∈ CC¹(A)`. -/
structure CC1 (A : DGAlg) where
  c0 : A.Carrier
  c0_deg : A.isDeg 1 c0
  c1 : A.Carrier → A.Carrier
  c1_add : ∀ a b, c1 (A.add a b) = A.add (c1 a) (c1 b)
  c1_deg : ∀ p a, A.isDeg p a → A.isDeg p (c1 a)

/-- Degree-2 dg Hochschild cochain `φ = (φ₀, φ₁, φ₂) ∈ CC²(A)`. -/
structure CC2 (A : DGAlg) where
  c0 : A.Carrier
  c0_deg : A.isDeg 2 c0
  c1 : A.Carrier → A.Carrier
  c1_add : ∀ a b, c1 (A.add a b) = A.add (c1 a) (c1 b)
  c1_deg : ∀ p a, A.isDeg p a → A.isDeg (p + 1) (c1 a)
  c2 : A.Carrier → A.Carrier → A.Carrier
  c2_add_left : ∀ a₁ a₂ b, c2 (A.add a₁ a₂) b = A.add (c2 a₁ b) (c2 a₂ b)
  c2_add_right : ∀ a b₁ b₂, c2 a (A.add b₁ b₂) = A.add (c2 a b₁) (c2 a b₂)
  c2_deg : ∀ p q a b, A.isDeg p a → A.isDeg q b → A.isDeg (p + q) (c2 a b)

/-- Degree-2 dg Hochschild cocycle condition `D₂(φ) = 0` on homogeneous inputs:
- 0-ary: `d(φ₀) = 0`,
- 1-ary: `(d(φ₁ a) + φ₁(d a)) - (a·φ₀ - φ₀·a) = 0` (`φ₁` is the homotopy for centrality of `φ₀`),
- 2-ary: `(d(φ₂ a b) - φ₂(d a, b) - (-1)^p φ₂(a, d b)) - ((-1)^p a·φ₁ b - φ₁(a·b) + φ₁ a·b) = 0`,
- 3-ary: `a·φ₂(b, c) - φ₂(a·b, c) + φ₂(a, b·c) - φ₂(a, b)·c = 0`. -/
def isCocycle2 (A : DGAlg) (φ : CC2 A) : Prop :=
  (A.d φ.c0 = A.zero) ∧
  (∀ p a, A.isDeg p a →
    dgaSub A (A.add (A.d (φ.c1 a)) (φ.c1 (A.d a)))
      (dgaSub A (A.mul a φ.c0) (A.mul φ.c0 a)) = A.zero) ∧
  (∀ p q a b, A.isDeg p a → A.isDeg q b →
    dgaSub A
      (dgaSub A (dgaSub A (A.d (φ.c2 a b)) (φ.c2 (A.d a) b))
        (negIfOdd A p (φ.c2 a (A.d b))))
      (A.add (dgaSub A (negIfOdd A p (A.mul a (φ.c1 b))) (φ.c1 (A.mul a b)))
        (A.mul (φ.c1 a) b)) = A.zero) ∧
  (∀ p q r a b c, A.isDeg p a → A.isDeg q b → A.isDeg r c →
    dgaSub A
      (A.add (dgaSub A (A.mul a (φ.c2 b c)) (φ.c2 (A.mul a b) c))
        (φ.c2 a (A.mul b c)))
      (A.mul (φ.c2 a b) c) = A.zero)

/-- Degree-2 dg Hochschild coboundary condition `φ = D₁(ψ)` on homogeneous inputs:
- 0-ary: `φ₀ = d(ψ₀)`,
- 1-ary: `φ₁(a) = (d(ψ₁ a) - ψ₁(d a)) + ((-1)^p a·ψ₀ - ψ₀·a)`,
- 2-ary: `φ₂(a, b) = a·ψ₁(b) - ψ₁(a·b) + ψ₁(a)·b`. -/
def isCoboundary2 (A : DGAlg) (φ : CC2 A) : Prop :=
  ∃ ψ : CC1 A,
    (φ.c0 = A.d ψ.c0) ∧
    (∀ p a, A.isDeg p a →
      φ.c1 a = A.add (dgaSub A (A.d (ψ.c1 a)) (ψ.c1 (A.d a)))
        (dgaSub A (negIfOdd A p (A.mul a ψ.c0)) (A.mul ψ.c0 a))) ∧
    (∀ p q a b, A.isDeg p a → A.isDeg q b →
      φ.c2 a b = A.add (dgaSub A (A.mul a (ψ.c1 b)) (ψ.c1 (A.mul a b)))
        (A.mul (ψ.c1 a) b))

/-- Difference of two degree-2 cochains `φ - φ'`. -/
def cc2Sub (A : DGAlg) (φ φ' : CC2 A) : CC2 A where
  c0 := dgaSub A φ.c0 φ'.c0
  c0_deg := A.isDeg_add 2 _ _ φ.c0_deg (A.isDeg_neg 2 _ φ'.c0_deg)
  c1 a := dgaSub A (φ.c1 a) (φ'.c1 a)
  c1_add a b := by
    unfold dgaSub; rw [φ.c1_add, φ'.c1_add]
    show A.add (A.add (φ.c1 a) (φ.c1 b)) (A.neg (A.add (φ'.c1 a) (φ'.c1 b))) =
      A.add (A.add (φ.c1 a) (A.neg (φ'.c1 a))) (A.add (φ.c1 b) (A.neg (φ'.c1 b)))
    have hadd_zero : ∀ u, A.add u A.zero = u := fun u => Eq.trans (A.add_comm u A.zero) (A.zero_add u)
    have hadd_rneg : ∀ u, A.add u (A.neg u) = A.zero := fun u => Eq.trans (A.add_comm u (A.neg u)) (A.add_left_neg u)
    have hneg_add : ∀ u v, A.neg (A.add u v) = A.add (A.neg v) (A.neg u) := by
      intro u v
      have h : A.add (A.add (A.neg v) (A.neg u)) (A.add u v) = A.zero := by
        rw [A.add_assoc, ← A.add_assoc (A.neg u) u v, A.add_left_neg, A.zero_add, A.add_left_neg]
      have h2 := congrArg (fun t => A.add t (A.neg (A.add u v))) h
      rw [A.add_assoc, hadd_rneg, hadd_zero, A.zero_add] at h2
      exact h2.symm
    rw [hneg_add, A.add_comm (A.neg (φ'.c1 b)) (A.neg (φ'.c1 a)),
        A.add_assoc (φ.c1 a), ← A.add_assoc (φ.c1 b) (A.neg (φ'.c1 a)),
        A.add_comm (φ.c1 b) (A.neg (φ'.c1 a)), A.add_assoc (A.neg (φ'.c1 a)), ← A.add_assoc]
  c1_deg p a ha := A.isDeg_add (p + 1) _ _ (φ.c1_deg p a ha) (A.isDeg_neg (p + 1) _ (φ'.c1_deg p a ha))
  c2 a b := dgaSub A (φ.c2 a b) (φ'.c2 a b)
  c2_add_left a₁ a₂ b := by
    unfold dgaSub; rw [φ.c2_add_left, φ'.c2_add_left]
    show A.add (A.add (φ.c2 a₁ b) (φ.c2 a₂ b)) (A.neg (A.add (φ'.c2 a₁ b) (φ'.c2 a₂ b))) =
      A.add (A.add (φ.c2 a₁ b) (A.neg (φ'.c2 a₁ b))) (A.add (φ.c2 a₂ b) (A.neg (φ'.c2 a₂ b)))
    have hadd_zero : ∀ u, A.add u A.zero = u := fun u => Eq.trans (A.add_comm u A.zero) (A.zero_add u)
    have hadd_rneg : ∀ u, A.add u (A.neg u) = A.zero := fun u => Eq.trans (A.add_comm u (A.neg u)) (A.add_left_neg u)
    have hneg_add : ∀ u v, A.neg (A.add u v) = A.add (A.neg v) (A.neg u) := by
      intro u v
      have h : A.add (A.add (A.neg v) (A.neg u)) (A.add u v) = A.zero := by
        rw [A.add_assoc, ← A.add_assoc (A.neg u) u v, A.add_left_neg, A.zero_add, A.add_left_neg]
      have h2 := congrArg (fun t => A.add t (A.neg (A.add u v))) h
      rw [A.add_assoc, hadd_rneg, hadd_zero, A.zero_add] at h2
      exact h2.symm
    rw [hneg_add, A.add_comm (A.neg (φ'.c2 a₂ b)) (A.neg (φ'.c2 a₁ b)),
        A.add_assoc (φ.c2 a₁ b), ← A.add_assoc (φ.c2 a₂ b) (A.neg (φ'.c2 a₁ b)),
        A.add_comm (φ.c2 a₂ b) (A.neg (φ'.c2 a₁ b)), A.add_assoc (A.neg (φ'.c2 a₁ b)), ← A.add_assoc]
  c2_add_right a b₁ b₂ := by
    unfold dgaSub; rw [φ.c2_add_right, φ'.c2_add_right]
    show A.add (A.add (φ.c2 a b₁) (φ.c2 a b₂)) (A.neg (A.add (φ'.c2 a b₁) (φ'.c2 a b₂))) =
      A.add (A.add (φ.c2 a b₁) (A.neg (φ'.c2 a b₁))) (A.add (φ.c2 a b₂) (A.neg (φ'.c2 a b₂)))
    have hadd_zero : ∀ u, A.add u A.zero = u := fun u => Eq.trans (A.add_comm u A.zero) (A.zero_add u)
    have hadd_rneg : ∀ u, A.add u (A.neg u) = A.zero := fun u => Eq.trans (A.add_comm u (A.neg u)) (A.add_left_neg u)
    have hneg_add : ∀ u v, A.neg (A.add u v) = A.add (A.neg v) (A.neg u) := by
      intro u v
      have h : A.add (A.add (A.neg v) (A.neg u)) (A.add u v) = A.zero := by
        rw [A.add_assoc, ← A.add_assoc (A.neg u) u v, A.add_left_neg, A.zero_add, A.add_left_neg]
      have h2 := congrArg (fun t => A.add t (A.neg (A.add u v))) h
      rw [A.add_assoc, hadd_rneg, hadd_zero, A.zero_add] at h2
      exact h2.symm
    rw [hneg_add, A.add_comm (A.neg (φ'.c2 a b₂)) (A.neg (φ'.c2 a b₁)),
        A.add_assoc (φ.c2 a b₁), ← A.add_assoc (φ.c2 a b₂) (A.neg (φ'.c2 a b₁)),
        A.add_comm (φ.c2 a b₂) (A.neg (φ'.c2 a b₁)), A.add_assoc (A.neg (φ'.c2 a b₁)), ← A.add_assoc]
  c2_deg p q a b ha hb :=
    A.isDeg_add (p + q) _ _ (φ.c2_deg p q a b ha hb) (A.isDeg_neg (p + q) _ (φ'.c2_deg p q a b ha hb))

/-- Degree-2 Hochschild cocycles `Z²(CC(A))`. -/
def Z2HH (A : DGAlg) : Type :=
  { φ : CC2 A // isCocycle2 A φ }

/-- Zero degree-2 cochain in `CC²(A)`. -/
def cc2Zero (A : DGAlg) : CC2 A where
  c0 := A.zero
  c0_deg := A.isDeg_zero 2
  c1 _ := A.zero
  c1_add _ _ := (A.zero_add A.zero).symm
  c1_deg p _ _ := A.isDeg_zero (p + 1)
  c2 _ _ := A.zero
  c2_add_left _ _ _ := (A.zero_add A.zero).symm
  c2_add_right _ _ _ := (A.zero_add A.zero).symm
  c2_deg p q _ _ _ _ := A.isDeg_zero (p + q)

/-- Cohomology relation on `Z²(CC(A))`: `φ ~ φ'` iff `φ - φ'` is a coboundary `D₁(ψ)`. -/
def HH2Rel (A : DGAlg) (x y : Z2HH A) : Prop :=
  isCoboundary2 A (cc2Sub A x.1 y.1)

/-- Second dg Hochschild cohomology `HH²(A) = H²(CC•(A))`. -/
def HH2 (A : DGAlg) : Type :=
  Quot (HH2Rel A)

/-- Degree-2 cohomology `H²(A)` of the dg-algebra `A` itself (objectwise `Ext²`). -/
def Z2Deg (A : DGAlg) : Type :=
  { x : A.Carrier // A.isDeg 2 x ∧ A.d x = A.zero }

def H2DegRel (A : DGAlg) (x y : Z2Deg A) : Prop :=
  ∃ u : A.Carrier, A.isDeg 1 u ∧ A.d u = dgaSub A x.1 y.1

def H2Deg (A : DGAlg) : Type :=
  Quot (H2DegRel A)

/-- Zero element of `H²(A)`. -/
def h2DegZero (A : DGAlg) : H2Deg A :=
  Quot.mk _ ⟨A.zero, A.isDeg_zero 2, by
    have h := A.d_add A.zero A.zero
    rw [A.zero_add] at h
    have h2 := congrArg (fun t => A.add (A.neg (A.d A.zero)) t) h
    rw [A.add_left_neg, ← A.add_assoc, A.add_left_neg, A.zero_add] at h2
    exact h2.symm⟩

/-- Canonical forgetful map `ev₀ : HH²(A) → H²(A)` sending `[φ₀, φ₁, φ₂] ↦ [φ₀]`. -/
def ev0 (A : DGAlg) : HH2 A → H2Deg A :=
  Quot.lift (fun x => Quot.mk _ ⟨x.1.c0, x.1.c0_deg, x.2.1⟩) (by
    intro x y h
    rcases h with ⟨ψ, h0, _, _⟩
    exact Quot.sound ⟨ψ.c0, ψ.c0_deg, h0.symm⟩)

/-! ## 3. Concrete dg-algebras: `Z[ε]/(ε²)` and `Z` (concentrated in degree 0) -/

/-- Dual numbers `Z[ε]/(ε²)` concentrated in degree `0` (`d = 0`). -/
def dualNumDGA : DGAlg where
  Carrier := Int × Int
  zero := (0, 0)
  add x y := (x.1 + y.1, x.2 + y.2)
  neg x := (-x.1, -x.2)
  add_assoc a b c := Prod.ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _)
  zero_add a := Prod.ext (Int.zero_add _) (Int.zero_add _)
  add_comm a b := Prod.ext (Int.add_comm _ _) (Int.add_comm _ _)
  add_left_neg a := Prod.ext (Int.add_left_neg _) (Int.add_left_neg _)
  one := (1, 0)
  mul x y := (x.1 * y.1, x.1 * y.2 + x.2 * y.1)
  mul_assoc a b c := by
    apply Prod.ext
    · exact Int.mul_assoc a.1 b.1 c.1
    · show (a.1 * b.1) * c.2 + (a.1 * b.2 + a.2 * b.1) * c.1 =
        a.1 * (b.1 * c.2 + b.2 * c.1) + a.2 * (b.1 * c.1)
      rw [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.add_assoc]
  one_mul a := by
    apply Prod.ext
    · exact Int.one_mul a.1
    · show 1 * a.2 + 0 * a.1 = a.2
      rw [Int.one_mul, Int.zero_mul, Int.add_zero]
  mul_one a := by
    apply Prod.ext
    · exact Int.mul_one a.1
    · show a.1 * 0 + a.2 * 1 = a.2
      rw [Int.mul_zero, Int.mul_one, Int.zero_add]
  mul_add a b c := by
    apply Prod.ext
    · exact Int.mul_add a.1 b.1 c.1
    · show a.1 * (b.2 + c.2) + a.2 * (b.1 + c.1) =
        (a.1 * b.2 + a.2 * b.1) + (a.1 * c.2 + a.2 * c.1)
      rw [Int.mul_add, Int.mul_add, Int.add_assoc (a.1 * b.2),
          ← Int.add_assoc (a.1 * c.2) (a.2 * b.1), Int.add_comm (a.1 * c.2) (a.2 * b.1),
          Int.add_assoc (a.2 * b.1), ← Int.add_assoc]
  add_mul a b c := by
    apply Prod.ext
    · exact Int.add_mul a.1 b.1 c.1
    · show (a.1 + b.1) * c.2 + (a.2 + b.2) * c.1 =
        (a.1 * c.2 + a.2 * c.1) + (b.1 * c.2 + b.2 * c.1)
      rw [Int.add_mul, Int.add_mul, Int.add_assoc (a.1 * c.2),
          ← Int.add_assoc (b.1 * c.2) (a.2 * c.1), Int.add_comm (b.1 * c.2) (a.2 * c.1),
          Int.add_assoc (a.2 * c.1), ← Int.add_assoc]
  d _ := (0, 0)
  d_add _ _ := rfl
  d_d _ := rfl
  isDeg p x := p = 0 ∨ x = (0, 0)
  isDeg_zero _ := Or.inr rfl
  isDeg_add p a b ha hb := by
    cases ha with
    | inl hp => exact Or.inl hp
    | inr ha0 =>
      cases hb with
      | inl hp => exact Or.inl hp
      | inr hb0 => rw [ha0, hb0]; exact Or.inr rfl
  isDeg_neg p a ha := by
    cases ha with
    | inl hp => exact Or.inl hp
    | inr ha0 => rw [ha0]; exact Or.inr rfl
  isDeg_one := Or.inl rfl
  isDeg_mul p q a b ha hb := by
    cases ha with
    | inl hp =>
      cases hb with
      | inl hq => rw [hp, hq]; exact Or.inl rfl
      | inr hb0 =>
        rw [hb0]; right
        apply Prod.ext
        · exact Int.mul_zero a.1
        · show a.1 * 0 + a.2 * 0 = 0
          rw [Int.mul_zero, Int.mul_zero]; rfl
    | inr ha0 =>
      rw [ha0]; right
      apply Prod.ext
      · exact Int.zero_mul b.1
      · show 0 * b.2 + 0 * b.1 = 0
        rw [Int.zero_mul, Int.zero_mul]; rfl
  isDeg_d _ _ _ := Or.inr rfl
  leibniz p a b _ := by
    have hl : (0, 0).1 * b.1 = (0 : Int) := Int.zero_mul b.1
    have hr : (0, 0).1 * b.2 + (0, 0).2 * b.1 = (0 : Int) := by
      show 0 * b.2 + 0 * b.1 = 0
      rw [Int.zero_mul, Int.zero_mul]; rfl
    have hmul0_l : (0 * b.1, 0 * b.2 + 0 * b.1) = ((0 : Int), (0 : Int)) := Prod.ext hl hr
    have hmul0_r1 : a.1 * 0 = (0 : Int) := Int.mul_zero a.1
    have hmul0_r2 : a.1 * 0 + a.2 * 0 = (0 : Int) := by rw [Int.mul_zero, Int.mul_zero]; rfl
    show ((0 : Int), (0 : Int)) =
      (((0 : Int) * b.1, (0 : Int) * b.2 + (0 : Int) * b.1).1 +
        (if p % 2 == 0 then (a.1 * 0, a.1 * 0 + a.2 * 0) else (-(a.1 * 0), -(a.1 * 0 + a.2 * 0))).1,
       ((0 : Int) * b.1, (0 : Int) * b.2 + (0 : Int) * b.1).2 +
        (if p % 2 == 0 then (a.1 * 0, a.1 * 0 + a.2 * 0) else (-(a.1 * 0), -(a.1 * 0 + a.2 * 0))).2)
    rw [hmul0_l, hmul0_r2, hmul0_r1]
    cases (p % 2 == 0) <;> rfl

/-- The base ring `Z` concentrated in degree `0` (`d = 0`). -/
def intDGA : DGAlg where
  Carrier := Int
  zero := 0
  add := (· + ·)
  neg := (- ·)
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg
  one := 1
  mul := (· * ·)
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  mul_add := Int.mul_add
  add_mul := Int.add_mul
  d _ := 0
  d_add _ _ := rfl
  d_d _ := rfl
  isDeg p x := p = 0 ∨ x = 0
  isDeg_zero _ := Or.inr rfl
  isDeg_add p a b ha hb := by
    cases ha with
    | inl hp => exact Or.inl hp
    | inr ha0 =>
      cases hb with
      | inl hp => exact Or.inl hp
      | inr hb0 => rw [ha0, hb0]; exact Or.inr rfl
  isDeg_neg p a ha := by
    cases ha with
    | inl hp => exact Or.inl hp
    | inr ha0 => rw [ha0]; exact Or.inr rfl
  isDeg_one := Or.inl rfl
  isDeg_mul p q a b ha hb := by
    cases ha with
    | inl hp =>
      cases hb with
      | inl hq => rw [hp, hq]; exact Or.inl rfl
      | inr hb0 => rw [hb0, Int.mul_zero]; exact Or.inr rfl
    | inr ha0 => rw [ha0, Int.zero_mul]; exact Or.inr rfl
  isDeg_d _ _ _ := Or.inr rfl
  leibniz p a b _ := by
    show (0 : Int) = (0 * b) + (if p % 2 == 0 then a * 0 else -(a * 0))
    rw [Int.zero_mul, Int.mul_zero]
    cases (p % 2 == 0) <;> rfl

/-- Explicit pure 2-cochain `φ_dual = (0, 0, φ₂)` on `Z[ε]/(ε²)` with `φ₂(a₀+a₁ε, b₀+b₁ε) = a₁ b₁ · 1`. -/
def dualNumCocycle2 : CC2 dualNumDGA where
  c0 := (0, 0)
  c0_deg := Or.inr rfl
  c1 _ := (0, 0)
  c1_add _ _ := rfl
  c1_deg _ _ _ := Or.inr rfl
  c2 a b := (a.2 * b.2, 0)
  c2_add_left a₁ a₂ b := Prod.ext (Int.add_mul a₁.2 a₂.2 b.2) rfl
  c2_add_right a b₁ b₂ := Prod.ext (Int.mul_add a.2 b₁.2 b₂.2) rfl
  c2_deg p q a b ha hb := by
    cases ha with
    | inl hp =>
      cases hb with
      | inl hq => rw [hp, hq]; exact Or.inl rfl
      | inr hb0 => rw [hb0]; exact Or.inr (Prod.ext (Int.mul_zero a.2) rfl)
    | inr ha0 => rw [ha0]; exact Or.inr (Prod.ext (Int.zero_mul b.2) rfl)

/-! ## 4. Main theorem -/

/--
Main theorem for MathOverflow 483186 (*Natural transformation and Hochschild cohomology*):

1. **Căldăraru's derived-category vanishing theorem**:
   For every shifted additive category `C` with a heart `Heart` such that `Hom(F, F[2]) = 0` for
   all `F ∈ Heart` and every object admits a finite `HeartSplitting`, every natural transformation
   `η : Id_C ⇒ [2]` is identically zero (`∀ X, η.comp X = C.zero X (C.shift 2 X)`).

2. **DG Hochschild complex `CC•(A)` & why the argument fails for dg-categories**:
   For every dg-algebra `A`:
   - `D₂ ∘ D₁ = 0`: every coboundary (`isCoboundary2 A φ`) is a cocycle (`isCocycle2 A φ`);
   - Homotopy centrality of `ev₀`: for every `φ : Z2HH A` and every cocycle `a ∈ Z^p(A)`
     (`A.isDeg p a ∧ A.d a = A.zero`), the commutator `a · φ₀ - φ₀ · a` is the coboundary
     `A.d (φ₁ a)`;
   - Vanishing of `ev₀` when `H²(A) = 0`: if every `x : H2Deg A` equals `h2DegZero A`, then
     `ev0 A c = h2DegZero A` for all `c : HH2 A` (the homotopy-category shadow is always zero).

3. **Explicit non-degenerate dg witnesses (`A² = 0` yet `HH²(A) ≠ 0`, plus contrast `HH²(Z) = 0`)**:
   - For `dualNumDGA` (`Z[ε]/(ε²)` concentrated in degree `0`):
     * `∀ x : H2Deg dualNumDGA, x = h2DegZero dualNumDGA` (so `H² = 0` and `ev₀ = 0` identically);
     * `isCocycle2 dualNumDGA dualNumCocycle2` holds;
     * `¬ isCoboundary2 dualNumDGA dualNumCocycle2` (the pure 2-cochain `(0, 0, φ₂)` represents a
       genuine nonzero dg natural transformation in `ker(ev₀) ⊆ HH²(Z[ε]/(ε²))`).
   - For `intDGA` (`Z` concentrated in degree `0`):
     * every degree-2 dg Hochschild cocycle `φ : CC2 intDGA` is a coboundary (`HH²(Z) = 0`).

4. **Non-degenerate positive and negative witnesses for Clause 1**:
   - Positive witness: there exists a shifted additive category `C₁` with a heart `Heart₁`
     satisfying `Hom(F, F[2]) = 0` and `HeartSplitting` for all objects, yet possessing a
     heart object `F` with a **nonzero** degree-1 self-extension `e : C₁.Hom F (C₁.shift 1 F)`,
     `e ≠ C₁.zero F (C₁.shift 1 F)` (and every `η : NatShift2 C₁` vanishes).
   - Negative witness: there exists a shifted additive category `C₂` with a heart `Heart₂`
     satisfying `HeartSplitting` for all objects (where `Hom(F, F[2]) ≠ 0`) that carries a
     **nonzero** natural transformation `η : NatShift2 C₂` (`∃ X, η.comp X ≠ C₂.zero X (C₂.shift 2 X)`).
-/
theorem main :
    -- (1) Căldăraru's derived-category vanishing theorem
    (∀ (C : ShiftedAddCat) (Heart : C.Obj → Prop),
      (∀ F, Heart F → ∀ f : C.Hom F (C.shift 2 F), f = C.zero F (C.shift 2 F)) →
      (∀ X, Nonempty (HeartSplitting C Heart X)) →
      ∀ (η : NatShift2 C) (X : C.Obj), η.comp X = C.zero X (C.shift 2 X)) ∧
    -- (2) DG Hochschild complex: D₂ ∘ D₁ = 0, homotopy centrality of ev₀, and ev₀ = 0 when H²(A) = 0
    ((∀ (A : DGAlg) (φ : CC2 A), isCoboundary2 A φ → isCocycle2 A φ) ∧
     (∀ (A : DGAlg) (φ : Z2HH A) (p : Int) (a : A.Carrier),
       A.isDeg p a → A.d a = A.zero →
       dgaSub A (A.mul a φ.1.c0) (A.mul φ.1.c0 a) = A.d (φ.1.c1 a)) ∧
     (∀ (A : DGAlg), (∀ x : H2Deg A, x = h2DegZero A) →
       ∀ c : HH2 A, ev0 A c = h2DegZero A)) ∧
    -- (3) Explicit dg witnesses: Z[ε]/(ε²) has H² = 0 yet HH² ≠ 0; Z has HH² = 0
    ((∀ x : H2Deg dualNumDGA, x = h2DegZero dualNumDGA) ∧
     isCocycle2 dualNumDGA dualNumCocycle2 ∧
     ¬ isCoboundary2 dualNumDGA dualNumCocycle2 ∧
     (∀ φ : CC2 intDGA, isCocycle2 intDGA φ → isCoboundary2 intDGA φ)) ∧
    -- (4) Non-degenerate positive (Ext¹ ≠ 0, Ext² = 0) and negative (Ext² ≠ 0) witnesses for Clause 1
    ((∃ (C₁ : ShiftedAddCat) (Heart₁ : C₁.Obj → Prop),
        (∀ F, Heart₁ F → ∀ f : C₁.Hom F (C₁.shift 2 F), f = C₁.zero F (C₁.shift 2 F)) ∧
        (∀ X, Nonempty (HeartSplitting C₁ Heart₁ X)) ∧
        (∃ (F : C₁.Obj) (e : C₁.Hom F (C₁.shift 1 F)),
          Heart₁ F ∧ e ≠ C₁.zero F (C₁.shift 1 F))) ∧
     (∃ (C₂ : ShiftedAddCat) (Heart₂ : C₂.Obj → Prop),
        (∀ X, Nonempty (HeartSplitting C₂ Heart₂ X)) ∧
        (∃ (η : NatShift2 C₂) (X : C₂.Obj), η.comp X ≠ C₂.zero X (C₂.shift 2 X)))) := by
  sorry

end OMA.S_mo_483186
