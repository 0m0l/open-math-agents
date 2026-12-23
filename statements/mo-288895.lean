import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_288895

/-!
# MathOverflow 288895: A theorem of Gugenheim on twisted tensor products

Let $R$ be a commutative ring, $A$ a differential graded $R$-algebra (DGA),
and $C$ a finite-rank free differential graded $R$-coalgebra (DGC).
An $(A, C)$-bundle is a degree-$-1$ differential $D$ on the $(A, C)$-bimodule
$C \otimes_R A$ that is simultaneously a right $A$-module differential and a
left $C$-comodule coderivation satisfying $D^2 = 0$.

We formalize Gugenheim's theorem (cited in Husemoller-Moore-Stasheff, Remark 1.7):
1. **Bijective classification**: Every $(A, C)$-bundle is a twisted tensor
   product $C \otimes_\tau A$; explicitly, there is a bijection
   `ACBundle C A ≃ TwistingCochain C A` given by
   `D ↦ (i ↦ (ε ⊗ id_A)((D - d_0)(e_i ⊗ 1_A)))` and `τ ↦ d_0 + ∂_τ`.
2. **Functorial pushforward**: Any morphism of DGAs `φ : A -> A'` pushes
   twisting cochains forward (`τ ↦ φ ∘ τ`) and intertwines `id_C ⊗ φ` as a
   chain map `C ⊗_τ A -> C ⊗_{φ ∘ τ} A'`.
3. **Explicit reconstruction**: For every `(A, C)`-bundle `D`, the extracted
   cochain `τ_D` satisfies the Brown-Maurer-Cartan equation and `D = d_0 + ∂_{τ_D}`
   pointwise on `C ⊗_R A`.
4. **Non-degenerate positive and negative witnesses**:
   - A non-trivial twisted tensor product on the rank-3 divided-power coalgebra
     `Γ₂` and `ℤ[t]/(t²)` with `τ ≠ 0` and `D ≠ d_0`;
   - A Maurer-Cartan obstruction witness on `(Γ₂, ℤ)` where a degree-`-1` cochain
     fails the Maurer-Cartan equation and `(d_0 + ∂_τ)² ≠ 0`;
   - A non-colinear differential witness on `(Γ₂, ℤ[t]/(t²))` satisfying right
     `A`-linearity and `D² = 0` that fails left `C`-colinearity and cannot arise
     from any twisting cochain.
-/

/-! ## 1. Commutative rings, signs, finite sums, DGAs, and finite-rank DGCs -/

/-- A commutative ring packaged explicitly. -/
structure CommRingData where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- The Koszul sign `(-1)^k` in `R`. -/
def signR (R : CommRingData) (k : Int) : R.Carrier :=
  if k % 2 = 0 then R.one else R.neg R.one

/-- Finite sum over `Fin n` in `R`. -/
def sumFinR (R : CommRingData) : ∀ {n : Nat}, (Fin n → R.Carrier) → R.Carrier
  | 0, _ => R.zero
  | _ + 1, f => R.add (sumFinR R (fun i => f i.castSucc)) (f (Fin.last _))

/-- A differential graded `R`-algebra with grading involution `parity` (`a ↦ (-1)^|a| a`). -/
structure DGAlg (R : CommRingData) where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : R.Carrier → Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  d : Carrier → Carrier
  parity : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero
  one_smul : ∀ a, smul R.one a = a
  mul_smul : ∀ r s a, smul (R.mul r s) a = smul r (smul s a)
  smul_add : ∀ r a b, smul r (add a b) = add (smul r a) (smul r b)
  add_smul : ∀ r s a, smul (R.add r s) a = add (smul r a) (smul s a)
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  smul_mul_assoc : ∀ r a b, mul (smul r a) b = smul r (mul a b)
  mul_smul_comm : ∀ r a b, mul a (smul r b) = smul r (mul a b)
  d_add : ∀ a b, d (add a b) = add (d a) (d b)
  d_smul : ∀ r a, d (smul r a) = smul r (d a)
  d_d : ∀ a, d (d a) = zero
  d_mul : ∀ a b, d (mul a b) = add (mul (d a) b) (mul (parity a) (d b))
  parity_add : ∀ a b, parity (add a b) = add (parity a) (parity b)
  parity_smul : ∀ r a, parity (smul r a) = smul r (parity a)
  parity_one : parity one = one
  parity_mul : ∀ a b, parity (mul a b) = mul (parity a) (parity b)
  parity_parity : ∀ a, parity (parity a) = a
  parity_d : ∀ a, parity (d a) = neg (d (parity a))

/-- Finite sum over `Fin n` in a `DGAlg R`. -/
def sumFinA {R : CommRingData} (A : DGAlg R) : ∀ {n : Nat}, (Fin n → A.Carrier) → A.Carrier
  | 0, _ => A.zero
  | _ + 1, f => A.add (sumFinA A (fun i => f i.castSucc)) (f (Fin.last _))

/-- A morphism of differential graded `R`-algebras. -/
structure DGAlgHom {R : CommRingData} (A B : DGAlg R) where
  toFun : A.Carrier → B.Carrier
  map_one : toFun A.one = B.one
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (A.smul r x) = B.smul r (toFun x)
  map_mul : ∀ x y, toFun (A.mul x y) = B.mul (toFun x) (toFun y)
  map_d : ∀ x, toFun (A.d x) = B.d (toFun x)
  map_parity : ∀ x, toFun (A.parity x) = B.parity (toFun x)

/-- A finite-rank free differential graded `R`-coalgebra on basis `Fin rank`. -/
structure FinDGCoalg (R : CommRingData) where
  rank : Nat
  deg : Fin rank → Int
  ε : Fin rank → R.Carrier
  dC : Fin rank → Fin rank → R.Carrier
  Δ : Fin rank → Fin rank → Fin rank → R.Carrier
  dC_sign : ∀ i j, R.mul (signR R (deg j)) (dC i j) = R.neg (R.mul (signR R (deg i)) (dC i j))
  Δ_sign : ∀ i j k,
    R.mul (signR R (deg j)) (R.mul (signR R (deg k)) (Δ i j k)) =
      R.mul (signR R (deg i)) (Δ i j k)
  ε_sign : ∀ i, R.mul (signR R (deg i)) (ε i) = ε i
  dC_sq : ∀ i l, sumFinR R (fun j => R.mul (dC i j) (dC j l)) = R.zero
  coassoc : ∀ i p q k,
    sumFinR R (fun j => R.mul (Δ i j k) (Δ j p q)) =
      sumFinR R (fun r => R.mul (Δ i p r) (Δ r q k))
  counit_left : ∀ i k,
    sumFinR R (fun j => R.mul (ε j) (Δ i j k)) = if i = k then R.one else R.zero
  counit_right : ∀ i j,
    sumFinR R (fun k => R.mul (Δ i j k) (ε k)) = if i = j then R.one else R.zero
  Δ_chain : ∀ i l k,
    sumFinR R (fun m => R.mul (dC i m) (Δ m l k)) =
      R.add
        (sumFinR R (fun j => R.mul (Δ i j k) (dC j l)))
        (sumFinR R (fun r => R.mul (signR R (deg l)) (R.mul (Δ i l r) (dC r k))))
  ε_chain : ∀ i, sumFinR R (fun j => R.mul (dC i j) (ε j)) = R.zero

/-! ## 2. The (A, C)-bimodule C ⊗ A, (A, C)-bundles, and twisting cochains -/

/-- Underlying carrier of `C ⊗_R A`: functions `Fin C.rank → A.Carrier`,
representing `∑_i e_i ⊗ f(i)`. -/
abbrev TensorCarr {R : CommRingData} (C : FinDGCoalg R) (A : DGAlg R) : Type :=
  Fin C.rank → A.Carrier

/-- Elementary tensor `e_i ⊗ a ∈ C ⊗_R A`. -/
def basisTensor {R : CommRingData} {C : FinDGCoalg R} {A : DGAlg R}
    (i : Fin C.rank) (a : A.Carrier) : TensorCarr C A :=
  fun j => if j = i then a else A.zero

/-- Right `A`-action on `C ⊗_R A`: `(f · a)_j = f_j · a`. -/
def rAct {R : CommRingData} {C : FinDGCoalg R} {A : DGAlg R}
    (f : TensorCarr C A) (a : A.Carrier) : TensorCarr C A :=
  fun j => A.mul (f j) a

/-- Grading involution on `C ⊗_R A`: `(σ(f))_j = (-1)^{deg j} σ_A(f_j)`. -/
def parityTensor {R : CommRingData} {C : FinDGCoalg R} {A : DGAlg R}
    (f : TensorCarr C A) : TensorCarr C A :=
  fun j => A.smul (signR R (C.deg j)) (A.parity (f j))

/-- Counit evaluation `ε ⊗ id_A : C ⊗_R A -> A`. -/
def counitEval {R : CommRingData} {C : FinDGCoalg R} {A : DGAlg R}
    (f : TensorCarr C A) : A.Carrier :=
  sumFinA A (fun i => A.smul (C.ε i) (f i))

/-- The untwisted tensor product differential `d_0 = d_C ⊗ id_A + id_C ⊗ d_A` on `C ⊗_R A`. -/
def tensorDiff0 {R : CommRingData} (C : FinDGCoalg R) (A : DGAlg R)
    (f : TensorCarr C A) : TensorCarr C A :=
  fun j =>
    A.add
      (sumFinA A (fun i => A.smul (C.dC i j) (f i)))
      (A.smul (signR R (C.deg j)) (A.d (f j)))

/-- The cap perturbation `∂_τ : C ⊗_R A -> C ⊗_R A` induced by `τ : Fin C.rank → A.Carrier`. -/
def capPerturb {R : CommRingData} {C : FinDGCoalg R} {A : DGAlg R}
    (τ : Fin C.rank → A.Carrier) (f : TensorCarr C A) : TensorCarr C A :=
  fun j =>
    sumFinA A (fun i =>
      sumFinA A (fun k =>
        A.smul (R.mul (signR R (C.deg j)) (C.Δ i j k)) (A.mul (τ k) (f i))))

/-- The twisted tensor product differential `d_τ = d_0 + ∂_τ` on `C ⊗_R A`. -/
def twistedDiff {R : CommRingData} {C : FinDGCoalg R} {A : DGAlg R}
    (τ : Fin C.rank → A.Carrier) (f : TensorCarr C A) : TensorCarr C A :=
  fun j => A.add (tensorDiff0 C A f j) (capPerturb τ f j)

/-- The Brown-Maurer-Cartan expression
`MC(τ)(i) = d_A(τ i) + (τ ∘ d_C)(i) + (τ ⋆ τ)(i)`. -/
def mcExpr {R : CommRingData} {C : FinDGCoalg R} {A : DGAlg R}
    (τ : Fin C.rank → A.Carrier) (i : Fin C.rank) : A.Carrier :=
  A.add
    (A.add
      (A.d (τ i))
      (sumFinA A (fun k => A.smul (C.dC i k) (τ k))))
    (sumFinA A (fun q =>
      sumFinA A (fun k =>
        A.smul (R.mul (signR R (C.deg q)) (C.Δ i q k)) (A.mul (τ q) (τ k)))))

/-- A twisting cochain `τ : C -> A` of degree `-1` satisfying the Brown-Maurer-Cartan equation. -/
structure TwistingCochain {R : CommRingData} (C : FinDGCoalg R) (A : DGAlg R) where
  τ : Fin C.rank → A.Carrier
  τ_parity : ∀ k, A.parity (τ k) = A.neg (A.smul (signR R (C.deg k)) (τ k))
  mc : ∀ i, mcExpr τ i = A.zero

/-- An `(A, C)`-bundle structure on `C ⊗_R A`: a degree-`-1` differential `D`
that is a right `A`-module differential, a left `C`-comodule coderivation, and satisfies `D² = 0`. -/
structure ACBundle {R : CommRingData} (C : FinDGCoalg R) (A : DGAlg R) where
  D : TensorCarr C A → TensorCarr C A
  D_add : ∀ f g j, D (fun i => A.add (f i) (g i)) j = A.add (D f j) (D g j)
  D_smul : ∀ r f j, D (fun i => A.smul r (f i)) j = A.smul r (D f j)
  D_parity : ∀ f j, parityTensor (D f) j = A.neg (D (parityTensor f) j)
  D_right_deriv : ∀ f a j,
    D (rAct f a) j = A.add (rAct (D f) a j) (rAct (parityTensor f) (A.d a) j)
  D_left_coderiv : ∀ f j k,
    sumFinA A (fun i => A.smul (C.Δ i j k) (D f i)) =
      A.add
        (sumFinA A (fun p => A.smul (C.dC p j) (sumFinA A (fun i => A.smul (C.Δ i p k) (f i)))))
        (A.smul (signR R (C.deg j))
          (D (fun m => sumFinA A (fun i => A.smul (C.Δ i j m) (f i))) k))
  D_sq : ∀ f j, D (D f) j = A.zero

/-- Gugenheim's extraction map `τ_D(i) = (ε ⊗ id_A)((D - d_0)(e_i ⊗ 1_A))`. -/
def extractCochain {R : CommRingData} {C : FinDGCoalg R} {A : DGAlg R}
    (B : ACBundle C A) (i : Fin C.rank) : A.Carrier :=
  counitEval (fun j => A.add (B.D (basisTensor i A.one) j) (A.neg (tensorDiff0 C A (basisTensor i A.one) j)))

/-! ## 3. Concrete witnesses over ℤ, Γ₂, and ℤ[t]/(t²) -/

/-- The commutative ring `ℤ`. -/
abbrev intRing : CommRingData where
  Carrier := Int
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add

/-- `ℤ` as a DGA concentrated in degree `0` with `d = 0` and `parity = id`. -/
def intDGAlg : DGAlg intRing where
  Carrier := Int
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  smul := Int.mul
  mul := Int.mul
  d _ := 0
  parity a := a
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg
  one_smul := Int.one_mul
  mul_smul := Int.mul_assoc
  smul_add := Int.mul_add
  add_smul := Int.add_mul
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul
  smul_mul_assoc := Int.mul_assoc
  mul_smul_comm r a b := by
    change a * (r * b) = r * (a * b)
    rw [← Int.mul_assoc, Int.mul_comm a r, Int.mul_assoc]
  d_add _ _ := rfl
  d_smul r _ := (Int.mul_zero r).symm
  d_d _ := rfl
  d_mul a b := by
    change (0 : Int) = 0 * b + a * 0
    rw [Int.zero_mul, Int.mul_zero]
    rfl
  parity_add _ _ := rfl
  parity_smul _ _ := rfl
  parity_one := rfl
  parity_mul _ _ := rfl
  parity_parity _ := rfl
  parity_d _ := rfl

/-- The dual numbers `ℤ[t]/(t²)` as a DGA in even degree (`d = 0`, `parity = id`). -/
def dualNumDGAlg : DGAlg intRing where
  Carrier := Int × Int
  zero := (0, 0)
  one := (1, 0)
  add x y := (Int.add x.1 y.1, Int.add x.2 y.2)
  neg x := (Int.neg x.1, Int.neg x.2)
  smul r x := (Int.mul r x.1, Int.mul r x.2)
  mul x y := (Int.mul x.1 y.1, Int.add (Int.mul x.1 y.2) (Int.mul x.2 y.1))
  d _ := (0, 0)
  parity x := x
  add_assoc x y z := Prod.ext (Int.add_assoc x.1 y.1 z.1) (Int.add_assoc x.2 y.2 z.2)
  zero_add x := Prod.ext (Int.zero_add x.1) (Int.zero_add x.2)
  add_comm x y := Prod.ext (Int.add_comm x.1 y.1) (Int.add_comm x.2 y.2)
  add_left_neg x := Prod.ext (Int.add_left_neg x.1) (Int.add_left_neg x.2)
  one_smul x := Prod.ext (Int.one_mul x.1) (Int.one_mul x.2)
  mul_smul r s x := Prod.ext (Int.mul_assoc r s x.1) (Int.mul_assoc r s x.2)
  smul_add r x y := Prod.ext (Int.mul_add r x.1 y.1) (Int.mul_add r x.2 y.2)
  add_smul r s x := Prod.ext (Int.add_mul r s x.1) (Int.add_mul r s x.2)
  mul_assoc x y z := by
    apply Prod.ext
    · exact Int.mul_assoc x.1 y.1 z.1
    · change (x.1 * y.1) * z.2 + (x.1 * y.2 + x.2 * y.1) * z.1 =
        x.1 * (y.1 * z.2 + y.2 * z.1) + x.2 * (y.1 * z.1)
      rw [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.add_assoc]
  one_mul x := by
    apply Prod.ext
    · exact Int.one_mul x.1
    · change 1 * x.2 + 0 * x.1 = x.2
      rw [Int.one_mul, Int.zero_mul, Int.add_zero]
  mul_one x := by
    apply Prod.ext
    · exact Int.mul_one x.1
    · change x.1 * 0 + x.2 * 1 = x.2
      rw [Int.mul_zero, Int.mul_one, Int.zero_add]
  left_distrib x y z := by
    apply Prod.ext
    · exact Int.mul_add x.1 y.1 z.1
    · change x.1 * (y.2 + z.2) + x.2 * (y.1 + z.1) =
        (x.1 * y.2 + x.2 * y.1) + (x.1 * z.2 + x.2 * z.1)
      rw [Int.mul_add, Int.mul_add, Int.add_assoc (x.1 * y.2), ← Int.add_assoc (x.1 * z.2),
          Int.add_comm (x.1 * z.2) (x.2 * y.1), Int.add_assoc (x.2 * y.1), ← Int.add_assoc (x.1 * y.2)]
  right_distrib x y z := by
    apply Prod.ext
    · exact Int.add_mul x.1 y.1 z.1
    · change (x.1 + y.1) * z.2 + (x.2 + y.2) * z.1 =
        (x.1 * z.2 + x.2 * z.1) + (y.1 * z.2 + y.2 * z.1)
      rw [Int.add_mul, Int.add_mul, Int.add_assoc (x.1 * z.2), ← Int.add_assoc (y.1 * z.2),
          Int.add_comm (y.1 * z.2) (x.2 * z.1), Int.add_assoc (x.2 * z.1), ← Int.add_assoc (x.1 * z.2)]
  smul_mul_assoc r x y := by
    apply Prod.ext
    · exact Int.mul_assoc r x.1 y.1
    · change (r * x.1) * y.2 + (r * x.2) * y.1 = r * (x.1 * y.2 + x.2 * y.1)
      rw [Int.mul_add, Int.mul_assoc, Int.mul_assoc]
  mul_smul_comm r x y := by
    apply Prod.ext
    · change x.1 * (r * y.1) = r * (x.1 * y.1)
      rw [← Int.mul_assoc, Int.mul_comm x.1 r, Int.mul_assoc]
    · change x.1 * (r * y.2) + x.2 * (r * y.1) = r * (x.1 * y.2 + x.2 * y.1)
      rw [Int.mul_add, ← Int.mul_assoc x.1 r, Int.mul_comm x.1 r, Int.mul_assoc,
          ← Int.mul_assoc x.2 r, Int.mul_comm x.2 r, Int.mul_assoc]
  d_add _ _ := rfl
  d_smul r _ := Prod.ext (Int.mul_zero r).symm (Int.mul_zero r).symm
  d_d _ := rfl
  d_mul x y := by
    apply Prod.ext
    · change (0 : Int) = 0 * y.1 + x.1 * 0
      rw [Int.zero_mul, Int.mul_zero]; rfl
    · change (0 : Int) = (0 * y.2 + 0 * y.1) + (x.1 * 0 + x.2 * 0)
      rw [Int.zero_mul, Int.zero_mul, Int.mul_zero, Int.mul_zero]; rfl
  parity_add _ _ := rfl
  parity_smul _ _ := rfl
  parity_one := rfl
  parity_mul _ _ := rfl
  parity_parity _ := rfl
  parity_d _ := rfl

/-- The rank-3 truncated divided-power coalgebra `Γ₂ = ℤ e₀ ⊕ ℤ e₁ ⊕ ℤ e₂`
with `deg e_i = i`, `d_C = 0`, `ε(e_0) = 1`, and `Δ(e_i) = ∑_{j+k=i} e_j ⊗ e_k`. -/
def gamma2Coalg : FinDGCoalg intRing where
  rank := 3
  deg i := Int.ofNat i.1
  ε i := if i.1 = 0 then 1 else 0
  dC _ _ := 0
  Δ i j k := if j.1 + k.1 = i.1 then 1 else 0
  dC_sign _ _ := by
    change _ * (0 : Int) = -(_ * (0 : Int))
    rw [Int.mul_zero, Int.mul_zero]; rfl
  Δ_sign i j k := by
    revert i j k; decide
  ε_sign i := by
    revert i; decide
  dC_sq i l := by
    revert i l; decide
  coassoc i p q k := by
    revert i p q k; decide
  counit_left i k := by
    revert i k; decide
  counit_right i j := by
    revert i j; decide
  Δ_chain i l k := by
    revert i l k; decide
  ε_chain i := by
    revert i; decide

/-- The candidate degree-`-1` cochain `τ_bad(e₁) = 1`, `τ_bad(e₀) = τ_bad(e₂) = 0` on `(Γ₂, ℤ)`. -/
def gamma2BadCochain : Fin gamma2Coalg.rank → intDGAlg.Carrier :=
  fun i => if i.1 = 1 then (1 : Int) else (0 : Int)

/-! ## 4. Main theorem -/

/--
Main theorem for MathOverflow 288895 (*A theorem of Gugenheim on twisted tensor products*):

1. **Gugenheim's classification theorem**: For any commutative ring `R`, any
   finite-rank free DGC `C`, and any DGA `A`, there is a bijection
   `ACBundle C A ≃ TwistingCochain C A` whose forward map extracts
   `τ_D(i) = (ε ⊗ id_A)((D - d_0)(e_i ⊗ 1_A))` and whose inverse builds the
   twisted tensor product differential `d_τ = d_0 + ∂_τ`; in particular, every
   `(A, C)`-bundle is a twisted tensor product.
2. **Functorial pushforward**: For any DGA morphism `φ : A -> A'` and any
   twisting cochain `τ : TwistingCochain C A`, `φ ∘ τ` is a twisting cochain
   in `TwistingCochain C A'` and `id_C ⊗ φ` is a chain map
   `(C ⊗_τ A, d_τ) -> (C ⊗_{φ ∘ τ} A', d_{φ ∘ τ})`.
3. **Non-degenerate positive and negative witnesses**:
   - Positive witness: On `(Γ₂, ℤ[t]/(t²))`, there exists a twisting cochain `τ`
     with `τ(e₁) ≠ 0` whose twisted tensor differential `d_τ` is an `(A, C)`-bundle
     strictly different from the untwisted differential `d_0`;
   - Maurer-Cartan obstruction witness: On `(Γ₂, ℤ)`, `gamma2BadCochain` has the
     correct degree-`-1` parity yet `mcExpr gamma2BadCochain 2 ≠ 0` and
     `(twistedDiff gamma2BadCochain)² ≠ 0`;
   - Left-colinearity necessity witness: On `(Γ₂, ℤ[t]/(t²))`, there exists an
     `R`-linear, degree-`-1`, right `A`-derivation `D` with `D² = 0` that is NOT
     of the form `twistedDiff τ` for any `τ : Fin 3 → ℤ[t]/(t²)`.
-/
theorem main :
    -- (1) Gugenheim's theorem: ACBundle C A ≃ TwistingCochain C A with explicit maps
    (∀ (R : CommRingData) (C : FinDGCoalg R) (A : DGAlg R),
      ∃ e : ACBundle C A ≃ TwistingCochain C A,
        (∀ B i, (e B).τ i = extractCochain B i) ∧
        (∀ T f j, (e.symm T).D f j = twistedDiff T.τ f j) ∧
        (∀ (B : ACBundle C A) f j, B.D f j = twistedDiff (extractCochain B) f j)) ∧
    -- (2) Functorial pushforward of twisting cochains along DGA morphisms
    (∀ (R : CommRingData) (C : FinDGCoalg R) (A A' : DGAlg R) (φ : DGAlgHom A A')
        (T : TwistingCochain C A),
      ∃ T' : TwistingCochain C A',
        (∀ i, T'.τ i = φ.toFun (T.τ i)) ∧
        (∀ f j, φ.toFun (twistedDiff T.τ f j) = twistedDiff T'.τ (fun i => φ.toFun (f i)) j)) ∧
    -- (3) Non-degenerate positive and negative witnesses
    ((∃ T : TwistingCochain gamma2Coalg dualNumDGAlg,
        T.τ ⟨1, by decide⟩ ≠ dualNumDGAlg.zero ∧
        ∃ f j, twistedDiff T.τ f j ≠ tensorDiff0 gamma2Coalg dualNumDGAlg f j) ∧
     ((∀ k, intDGAlg.parity (gamma2BadCochain k) =
          intDGAlg.neg (intDGAlg.smul (signR intRing (gamma2Coalg.deg k)) (gamma2BadCochain k))) ∧
      mcExpr gamma2BadCochain ⟨2, by decide⟩ ≠ intDGAlg.zero ∧
      ∃ f j,
        twistedDiff gamma2BadCochain (twistedDiff gamma2BadCochain f) j ≠ intDGAlg.zero) ∧
     (∃ D : TensorCarr gamma2Coalg dualNumDGAlg → TensorCarr gamma2Coalg dualNumDGAlg,
        (∀ f g j, D (fun i => dualNumDGAlg.add (f i) (g i)) j = dualNumDGAlg.add (D f j) (D g j)) ∧
        (∀ r f j, D (fun i => dualNumDGAlg.smul r (f i)) j = dualNumDGAlg.smul r (D f j)) ∧
        (∀ f j, parityTensor (D f) j = dualNumDGAlg.neg (D (parityTensor f) j)) ∧
        (∀ f a j, D (rAct f a) j =
          dualNumDGAlg.add (rAct (D f) a j) (rAct (parityTensor f) (dualNumDGAlg.d a) j)) ∧
        (∀ f j, D (D f) j = dualNumDGAlg.zero) ∧
        (∀ τ : Fin gamma2Coalg.rank → dualNumDGAlg.Carrier,
          ∃ f j, D f j ≠ twistedDiff τ f j))) := by
  sorry

end OMA.S_mo_288895
