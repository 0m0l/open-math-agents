import Mathlib.Logic.Equiv.Defs

/-!
# Formalization of MO-486855: Dual of a Coalgebra in the Setting of a Ring Spectrum

We formalize the algebraic duality underlying stable cohomology operations `E^*(E)` and
cooperations `E_*(E)` over a commutative ring `R` (modeling `E_* = E^{-*}(S^0)` when `E_*(E)`
is flat over `E_*`), answering all parts of MO-486855:

1. **Dual Algebra & Bimodule Actions (Clarke–Crossley–Whitehouse, Thm 2.2)**:
   For any finite-rank free `R`-coalgebra `C` with comultiplication `Δ` and counit `ε`,
   its dual `C^* = (Fin n → R)` equipped with the convolution product
   `(α * β)(k) = ∑_{i,j} Δ(k, i, j) α(i) β(j)` and unit `ε` is an associative unital `R`-algebra.
   Moreover, `C` carries canonical commuting left and right unital actions of `(C^*, *, ε)`
   (`α ⇀ x` and `x ↼ α`) whose counit evaluation recovers the Kronecker pairing
   `ε(α ⇀ x) = ⟨α, x⟩ = ε(x ↼ α)`.
2. **Kronecker Pairing & Strong Duality**:
   Given an associative unital `R`-algebra `A` with a Kronecker pairing `⟨-, -⟩ : A × C → R`
   dual to `(Δ, ε)` (i.e., `κ : A → C^*` is a unital algebra homomorphism):
   - Under **strong duality** (injective `κ`, so classes in `A` are uniquely determined by
     their Kronecker pairing), the multiplication on `A` dual to `Δ` is **unique**; when `κ`
     is bijective, `A` is canonically isomorphic to `(C^*, *, ε)`.
   - **Without strong duality** (non-injective `κ`), two distinct associative unital
     multiplications on `A` can satisfy the exact same Kronecker duality with `(Δ, ε)`.
3. **Convolution Multiplication vs. Basis-Pointwise Multiplication**:
   The convolution product `*` (with unit `ε`) agrees with the basis-pointwise product `⊙`
   (with unit `1`) **if and only if** every basis element is group-like
   (`Δ(e_k) = e_k ⊗ e_k` and `ε(e_k) = 1`).
4. **Non-degenerate Positive & Negative Witnesses**:
   - Positive witness: the rank-2 group-like coalgebra over `Int` where convolution and
     pointwise multiplication agree identically.
   - Negative witness 1 (no strong duality): `Int × Int` paired with the rank-1 coalgebra
     over `Int` admits two distinct associative unital multiplications with identical
     Kronecker duality.
   - Negative witness 2 (dual-numbers / primitive coalgebra over `Int`, modeling `ku_*(ku)`):
     satisfies strong duality, yet convolution and pointwise multiplication disagree
     (`δ₁ * δ₁ = 0 ≠ δ₁ = δ₁ ⊙ δ₁`).
   - Negative witness 3 (2×2 matrix coalgebra over `Int`): satisfies strong duality, yet
     convolution is non-commutative whereas pointwise multiplication is commutative.
-/

namespace OMA.S_mo_486855

/-- A commutative ring with unit. -/
structure CommRingData where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

/-- Finite sum over `Fin n` in a commutative ring. -/
def sumFin {R : CommRingData} : ∀ {n : Nat}, (Fin n → R.Carrier) → R.Carrier
  | 0, _ => R.zero
  | _ + 1, f => R.add (sumFin (fun i => f i.castSucc)) (f (Fin.last _))

/-- Kronecker delta in `R` on `Fin n`. -/
def kronDelta (R : CommRingData) {n : Nat} (i j : Fin n) : R.Carrier :=
  if i = j then R.one else R.zero

/-- Basis-pointwise multiplication on `C^* = (Fin n → R.Carrier)`. -/
def pwMul (R : CommRingData) {n : Nat} (α β : Fin n → R.Carrier) : Fin n → R.Carrier :=
  fun k => R.mul (α k) (β k)

/-- Unit of the basis-pointwise algebra on `C^*`. -/
def pwOne (R : CommRingData) (n : Nat) : Fin n → R.Carrier :=
  fun _ => R.one

/-- Canonical Kronecker pairing `⟨α, x⟩ = ∑_k α(k) x(k)` between `C^*` and `C`. -/
def pairing (R : CommRingData) {n : Nat} (α x : Fin n → R.Carrier) : R.Carrier :=
  sumFin (R := R) (fun k => R.mul (α k) (x k))

/-- A finite-rank free `R`-coalgebra of rank `n` given by structure constants
    `comul k i j` for `Δ(e_k) = ∑_{i,j} comul k i j · (e_i ⊗ e_j)` and `counit k = ε(e_k)`. -/
structure FinCoalgebra (R : CommRingData) (n : Nat) where
  comul : Fin n → Fin n → Fin n → R.Carrier
  counit : Fin n → R.Carrier
  coassoc : ∀ k a b c : Fin n,
    sumFin (fun i => R.mul (comul k i c) (comul i a b)) =
      sumFin (fun j => R.mul (comul k a j) (comul j b c))
  counit_left : ∀ k b : Fin n,
    sumFin (fun i => R.mul (counit i) (comul k i b)) = kronDelta R k b
  counit_right : ∀ k a : Fin n,
    sumFin (fun j => R.mul (comul k a j) (counit j)) = kronDelta R k a

namespace FinCoalgebra

variable {R : CommRingData} {n : Nat} (C : FinCoalgebra R n)

/-- Convolution product on the dual `C^* = (Fin n → R.Carrier)` induced by `Δ`. -/
def conv (α β : Fin n → R.Carrier) : Fin n → R.Carrier :=
  fun k => sumFin (fun i => sumFin (fun j => R.mul (C.comul k i j) (R.mul (α i) (β j))))

/-- Unit of the convolution algebra `C^*`, given by the counit `ε`. -/
def convUnit : Fin n → R.Carrier := C.counit

/-- Counit evaluation `ε(x) = ∑_k ε(e_k) x(k)` on `C`. -/
def evalCounit (x : Fin n → R.Carrier) : R.Carrier :=
  sumFin (fun k => R.mul (C.counit k) (x k))

/-- Canonical left action `α ⇀ x = (id ⊗ α)(Δ(x))` of `C^*` on `C`. -/
def leftAct (α x : Fin n → R.Carrier) : Fin n → R.Carrier :=
  fun i => sumFin (fun k => R.mul (x k) (sumFin (fun j => R.mul (C.comul k i j) (α j))))

/-- Canonical right action `x ↼ α = (α ⊗ id)(Δ(x))` of `C^*` on `C`. -/
def rightAct (x α : Fin n → R.Carrier) : Fin n → R.Carrier :=
  fun j => sumFin (fun k => R.mul (x k) (sumFin (fun i => R.mul (C.comul k i j) (α i))))

end FinCoalgebra

/-- An associative unital algebra (carrier + multiplication + unit). -/
structure AssocUnitalAlg where
  Carrier : Type
  mul : Carrier → Carrier → Carrier
  one : Carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a

/-- A Kronecker pairing `κ : A → C^*` making the multiplication on `A` dual to the
    comultiplication `Δ` and counit `ε` of `C`. -/
structure KroneckerDuality {R : CommRingData} {n : Nat}
    (A : AssocUnitalAlg) (C : FinCoalgebra R n) where
  κ : A.Carrier → (Fin n → R.Carrier)
  mul_dual : ∀ a b k, κ (A.mul a b) k = C.conv (κ a) (κ b) k
  one_dual : ∀ k, κ A.one k = C.convUnit k

/-! ### Concrete Ring and Coalgebra Witnesses over `Int` -/

/-- The commutative ring of integers `Int`. -/
def intRing : CommRingData where
  Carrier := Int
  zero := (0 : Int)
  one := (1 : Int)
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul

local instance : DecidableEq intRing.Carrier := inferInstanceAs (DecidableEq Int)

/-- Positive witness: rank-2 group-like coalgebra over `Int` (`Δ(e_k) = e_k ⊗ e_k`, `ε(e_k) = 1`). -/
def groupLikeCoalg : FinCoalgebra intRing 2 where
  comul := fun k i j => if i = k ∧ j = k then (1 : Int) else (0 : Int)
  counit := fun _ => (1 : Int)
  coassoc := by decide
  counit_left := by decide
  counit_right := by decide

/-- Rank-1 trivial coalgebra over `Int` (`Δ(e_0) = e_0 ⊗ e_0`, `ε(e_0) = 1`). -/
def trivialRank1Coalg : FinCoalgebra intRing 1 where
  comul := fun _ _ _ => (1 : Int)
  counit := fun _ => (1 : Int)
  coassoc := by decide
  counit_left := by decide
  counit_right := by decide

/-- Negative witness 2: rank-2 dual-numbers / primitive coalgebra over `Int`
    (`Δ(e_0) = e_0 ⊗ e_0`, `Δ(e_1) = e_0 ⊗ e_1 + e_1 ⊗ e_0`, `ε(e_0) = 1`, `ε(e_1) = 0`). -/
def dualNumCoalg : FinCoalgebra intRing 2 where
  comul := fun k i j =>
    match k.val, i.val, j.val with
    | 0, 0, 0 => (1 : Int)
    | 1, 0, 1 => (1 : Int)
    | 1, 1, 0 => (1 : Int)
    | _, _, _ => (0 : Int)
  counit := fun k => if k.val = 0 then (1 : Int) else (0 : Int)
  coassoc := by decide
  counit_left := by decide
  counit_right := by decide

/-- Negative witness 3: 2×2 matrix coalgebra over `Int` (`Fin 4` indexing `(r, c)` by `2*r + c`,
    with `Δ(e_{r,c}) = ∑_m e_{r,m} ⊗ e_{m,c}` and `ε(e_{r,c}) = δ_{r,c}`). -/
def mat2Coalg : FinCoalgebra intRing 4 where
  comul := fun k i j =>
    if i.val / 2 = k.val / 2 ∧ i.val % 2 = j.val / 2 ∧ j.val % 2 = k.val % 2 then (1 : Int)
    else (0 : Int)
  counit := fun k => if k.val / 2 = k.val % 2 then (1 : Int) else (0 : Int)
  coassoc := by decide
  counit_left := by decide
  counit_right := by decide

/-! ### Main Theorem -/

/-- Complete characterization of the dual algebra of a coalgebra, its canonical bimodule actions,
    the role of strong duality in uniquely determining composition from the Kronecker pairing,
    the exact criterion for agreement with pointwise multiplication, and non-degenerate witnesses. -/
theorem main :
    -- (1) Dual of a coalgebra is an associative unital algebra under convolution
    (∀ (R : CommRingData) (n : Nat) (C : FinCoalgebra R n) (α β γ : Fin n → R.Carrier),
      C.conv (C.conv α β) γ = C.conv α (C.conv β γ) ∧
      C.conv C.convUnit α = α ∧
      C.conv α C.convUnit = α)
    ∧
    -- (2) Canonical commuting left & right unital actions of C^* on C, recovering the pairing
    (∀ (R : CommRingData) (n : Nat) (C : FinCoalgebra R n) (α β x : Fin n → R.Carrier),
      C.leftAct (C.conv α β) x = C.leftAct α (C.leftAct β x) ∧
      C.leftAct C.convUnit x = x ∧
      C.rightAct x (C.conv α β) = C.rightAct (C.rightAct x α) β ∧
      C.rightAct x C.convUnit = x ∧
      C.rightAct (C.leftAct α x) β = C.leftAct α (C.rightAct x β) ∧
      C.evalCounit (C.leftAct α x) = pairing R α x ∧
      C.evalCounit (C.rightAct x α) = pairing R α x)
    ∧
    -- (3) Strong duality: if κ is injective, the dual multiplication is unique;
    --     if κ is bijective (Equiv), A is isomorphic as a unital algebra to (C^*, *, ε)
    (∀ (R : CommRingData) (n : Nat) (C : FinCoalgebra R n)
      (A : AssocUnitalAlg) (D : KroneckerDuality A C),
      Function.Injective D.κ →
      ∀ (mul' : A.Carrier → A.Carrier → A.Carrier),
        (∀ a b k, D.κ (mul' a b) k = C.conv (D.κ a) (D.κ b) k) →
        ∀ a b, mul' a b = A.mul a b)
    ∧
    (∀ (R : CommRingData) (n : Nat) (C : FinCoalgebra R n)
      (A : AssocUnitalAlg) (e : Equiv A.Carrier (Fin n → R.Carrier)),
      (∀ a b k, e (A.mul a b) k = C.conv (e a) (e b) k) →
      (∀ k, e A.one k = C.convUnit k) →
      ∀ α β, e.symm (C.conv α β) = A.mul (e.symm α) (e.symm β) ∧
        e.symm C.convUnit = A.one)
    ∧
    -- (4) Exact criterion: convolution agrees with basis-pointwise multiplication (and units)
    --     iff every basis element is group-like
    (∀ (R : CommRingData) (n : Nat) (C : FinCoalgebra R n),
      ((∀ α β, C.conv α β = pwMul R α β) ∧ C.convUnit = pwOne R n) ↔
      ((∀ k i j, C.comul k i j = if i = k ∧ j = k then R.one else R.zero) ∧
        (∀ k, C.counit k = R.one)))
    ∧
    -- (5) Positive witness: groupLikeCoalg satisfies conv = pwMul and convUnit = pwOne
    ((∀ α β, groupLikeCoalg.conv α β = pwMul intRing α β) ∧
      groupLikeCoalg.convUnit = pwOne intRing 2)
    ∧
    -- (6) Negative witness 1: without strong duality (non-injective Kronecker pairing),
    --     two distinct associative unital multiplications share the exact same duality
    (∃ A₁ A₂ : AssocUnitalAlg,
      ∃ e : A₁.Carrier = A₂.Carrier,
      ∃ D₁ : KroneckerDuality A₁ trivialRank1Coalg,
      ∃ D₂ : KroneckerDuality A₂ trivialRank1Coalg,
        (∀ a : A₁.Carrier, D₁.κ a = D₂.κ (e ▸ a)) ∧
        (∃ a b : A₁.Carrier, (e ▸ A₁.mul a b) ≠ A₂.mul (e ▸ a) (e ▸ b)))
    ∧
    -- (7) Negative witness 2: dualNumCoalg satisfies strong duality, yet convolution
    --     and pointwise multiplication disagree
    (∃ α : Fin 2 → intRing.Carrier,
      dualNumCoalg.conv α α ≠ pwMul intRing α α)
    ∧
    -- (8) Negative witness 3: mat2Coalg has non-commutative convolution while pointwise
    --     multiplication is commutative
    (∃ α β : Fin 4 → intRing.Carrier,
      mat2Coalg.conv α β ≠ mat2Coalg.conv β α ∧
      pwMul intRing α β = pwMul intRing β α) := by
  sorry

end OMA.S_mo_486855
