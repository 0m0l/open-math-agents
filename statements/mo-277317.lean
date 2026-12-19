import Mathlib.Init

/-!
# Dickson Polynomial Obstruction to the Higher Stiefel-Whitney Splitting Principle (MO-277317)

Formalizes the characteristic-2 polynomial algebra and Stiefel-Whitney obstruction
answering MathOverflow 277317 for real vector bundles `E` with `w_i(E) = 0` (`0 < i < 2^r`)
and building blocks `V = (L_1 ⊕ (1)) ⊗ ... ⊗ (L_{r+1} ⊕ (1))`:

1. Frobenius squaring in characteristic-2 polynomial rings: for any polynomial
   `p : ℕ → R` over a commutative ring `R` of characteristic 2 (`∀ x, x + x = 0`),
   `(p * p)(2k + 1) = 0` and `(p * p)(2k) = p(k)^2`.
2. Dickson / Moore linearized polynomial power-of-2 support theorem: the recursively
   defined polynomial `P_{n+1}(t) = P_n(t)^2 + a_n · P_n(t)` (modeling
   `∏_{c ∈ 𝔽_2^n} (t + c · x)`) vanishes in every degree `d` that is not a power of `2`.
3. Stiefel-Whitney degree gaps of a building block `V` of rank `2^{r+1}`:
   `w_i(V) = P_{r+1}(2^{r+1} - i)` vanishes for all `0 < i < 2^r` AND for all
   Dickson gap degrees `2^r < i < 2^r + 2^{r-1}` (when `r ≥ 2`, e.g., `i = 5` at `r = 2`
   and `i = 9, 10, 11` at `r = 3`).
4. Whitney product obstruction for arbitrary direct sums of building blocks:
   for any finite direct sum `W = ⨁_a V_a` of rank-`2^{r+1}` building blocks (`r ≥ 2`),
   the Whitney product `w(W) = ∏_a w(V_a)` STILL vanishes in all degrees `0 < k < 2^r`
   and in every Dickson gap degree `2^r < i < 2^r + 2^{r-1}`. Consequently, if
   `f^* : H^*(X; 𝔽_2) → H^*(Y; 𝔽_2)` is injective and `f^*(w_i(E)) = w_i(W)`, then
   `w_i(E)` must vanish in every Dickson gap degree (obstructing the splitting principle
   whenever `w_1(E) = ... = w_{2^r - 1}(E) = 0` yet `w_i(E) ≠ 0` in a gap degree).
-/

namespace OMA.S_mo_277317

/-- Lightweight commutative ring of characteristic `2` (modeling `H^*(Y; 𝔽_2)`). -/
structure CommRingF2 where
  /-- Underlying carrier type. -/
  Carrier : Type
  /-- Additive identity `0`. -/
  zero : Carrier
  /-- Multiplicative identity `1`. -/
  one : Carrier
  /-- Addition. -/
  add : Carrier → Carrier → Carrier
  /-- Multiplication. -/
  mul : Carrier → Carrier → Carrier
  /-- Right additive identity. -/
  add_zero : ∀ x : Carrier, add x zero = x
  /-- Left additive identity. -/
  zero_add : ∀ x : Carrier, add zero x = x
  /-- Associativity of addition. -/
  add_assoc : ∀ x y z : Carrier, add (add x y) z = add x (add y z)
  /-- Commutativity of addition. -/
  add_comm : ∀ x y : Carrier, add x y = add y x
  /-- Characteristic-2 law `x + x = 0`. -/
  add_self : ∀ x : Carrier, add x x = zero
  /-- Left multiplicative identity. -/
  one_mul : ∀ x : Carrier, mul one x = x
  /-- Multiplication by zero on the left. -/
  zero_mul : ∀ x : Carrier, mul zero x = zero
  /-- Commutativity of multiplication. -/
  mul_comm : ∀ x y : Carrier, mul x y = mul y x

/-- Finite sum `F 0 + F 1 + ... + F n` in a characteristic-2 ring `R`. -/
def sumUpToR (R : CommRingF2) (F : Nat → R.Carrier) : Nat → R.Carrier
  | 0 => F 0
  | n + 1 => R.add (sumUpToR R F n) (F (n + 1))

/-- Pointwise addition of polynomials/power series over `R`. -/
def polyAdd (R : CommRingF2) (p q : Nat → R.Carrier) (n : Nat) : R.Carrier :=
  R.add (p n) (q n)

/-- Scalar multiplication of a polynomial/power series over `R`. -/
def polyScale (R : CommRingF2) (a : R.Carrier) (p : Nat → R.Carrier) (n : Nat) : R.Carrier :=
  R.mul a (p n)

/-- Cauchy product of polynomials/power series over `R`. -/
def polyMul (R : CommRingF2) (p q : Nat → R.Carrier) (n : Nat) : R.Carrier :=
  sumUpToR R (fun k => R.mul (p k) (q (n - k))) n

/-- Inductive Moore/Dickson linearized polynomial `P_n(t)` over `R`:
    `P_0(t) = t` and `P_{n+1}(t) = P_n(t)^2 + a_n · P_n(t)`. -/
def moorePoly (R : CommRingF2) : List R.Carrier → (Nat → R.Carrier)
  | [] => fun d => if d = 1 then R.one else R.zero
  | a :: xs =>
    let P := moorePoly R xs
    polyAdd R (polyMul R P P) (polyScale R a P)

/-- Degree-`i` Stiefel-Whitney class `w_i(V)` of a rank-`2^n` building block `V`,
    extracted as the coefficient of `t^{2^n - i}` in `moorePoly R xs`. -/
def swBlock (R : CommRingF2) (xs : List R.Carrier) (i : Nat) : R.Carrier :=
  moorePoly R xs (2 ^ xs.length - i)

/-- Whitney product `∏_{w ∈ ws} w` of total Stiefel-Whitney series over `R`. -/
def whitneyProd (R : CommRingF2) : List (Nat → R.Carrier) → (Nat → R.Carrier)
  | [] => fun i => if i = 0 then R.one else R.zero
  | w :: ws => polyMul R w (whitneyProd R ws)

/-- Predicate asserting that `m` is a power of `2`. -/
def IsPow2 (m : Nat) : Prop :=
  ∃ j : Nat, m = 2 ^ j

/-- Complete four-part theorem for MO-277317:
    (1) Frobenius squaring in `R[t]`: `(p * p)(2k + 1) = 0` and `(p * p)(2k) = p(k)^2`.
    (2) Dickson power-of-2 support: `moorePoly R xs d = 0` whenever `¬ IsPow2 d`.
    (3) Building-block Stiefel-Whitney vanishing: for any `xs` of length `r + 1`,
        `swBlock R xs i = 0` for all `0 < i < 2^r` and (for `r ≥ 2`) for all Dickson
        gap degrees `2^r < i < 2^r + 2^{r-1}`.
    (4) Whitney product and pullback obstruction: for any finite list of rank-`2^{r+1}`
        building blocks (`r ≥ 2`) and any gap degree `2^r < i < 2^r + 2^{r-1}`, the
        Whitney product vanishes in degree `i`; hence if `f^*` is injective with
        `f^*(0) = 0` and maps `w_i(E)` to that Whitney product, then `w_i(E) = 0`. -/
theorem main :
    (∀ (R : CommRingF2) (p : Nat → R.Carrier) (k : Nat),
      polyMul R p p (2 * k + 1) = R.zero ∧
      polyMul R p p (2 * k) = R.mul (p k) (p k)) ∧
    (∀ (R : CommRingF2) (xs : List R.Carrier) (d : Nat),
      ¬ IsPow2 d → moorePoly R xs d = R.zero) ∧
    (∀ (R : CommRingF2) (r : Nat) (xs : List R.Carrier), xs.length = r + 1 →
      (∀ i : Nat, 0 < i → i < 2 ^ r → swBlock R xs i = R.zero) ∧
      (2 ≤ r → ∀ i : Nat, 2 ^ r < i → i < 2 ^ r + 2 ^ (r - 1) → swBlock R xs i = R.zero)) ∧
    (∀ (R : CommRingF2) (r : Nat), 2 ≤ r →
      ∀ (blocks : List (List R.Carrier)), (∀ xs ∈ blocks, xs.length = r + 1) →
      ∀ (i : Nat), 2 ^ r < i → i < 2 ^ r + 2 ^ (r - 1) →
        whitneyProd R (blocks.map (swBlock R)) i = R.zero ∧
        (∀ (HX : Type) (zX : HX) (fstar : HX → R.Carrier),
          (∀ x y : HX, fstar x = fstar y → x = y) →
          fstar zX = R.zero →
          ∀ wE : HX, fstar wE = whitneyProd R (blocks.map (swBlock R)) i → wE = zX)) := by
  sorry

end OMA.S_mo_277317
