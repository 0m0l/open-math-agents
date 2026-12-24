import Mathlib.Logic.Basic

namespace OMA.S_mo_95942

/-!
# Problem mo-95942: Explicit Formulas for the Dunkl Intertwining Operator `V_k`

We formalize from first principles over `ℚ` (`Rat`) the explicit closed-form construction,
1D Dunkl probability-measure integral representation, intertwining identities, uniqueness,
and Dunkl kernel eigenvalue equation for the Dunkl intertwining operator `V_k` associated
with the reflection group `ℤ₂^d` (answering MathOverflow 95942):

1. **Fundamental Theorem of Calculus & 1D Dunkl integral formula (Dunkl 1991)**:
   Defining the definite integral `intMinusOneOne p = ∫_{-1}^1 p(t) dt` on univariate
   polynomials `p ∈ ℚ[t]` and proving `intMinusOneOne (derivPoly1 p) = evalPoly1 p 1 - evalPoly1 p (-1)`,
   for every integer multiplicity `k ≥ 1` the Dunkl density `w_k(t) = (1 - t)^(k - 1) (1 + t)^k`
   is nonnegative on `[-1, 1]` with strictly positive total mass, normalizes
   `dunklIntertwining1D k [1] x = 1`, and satisfies on every monomial `t^n` the exact
   closed form `dunklIntertwining1D k (monomial1 n) x = dunklCoeff1D k n * x^n`, where
   `dunklCoeff1D κ n = ∏_{j=0}^{⌊(n+1)/2⌋ - 1} (2j + 1) / (2j + 1 + 2κ)`.
2. **Exact `d`-dimensional `ℤ₂^d` Dunkl operators**:
   On formal multivariate series/polynomials `P : (Fin d → Nat) → Rat`, the Dunkl operator
   `dunklOpMV k j` agrees pointwise on every monomial `x^β` (`x_j ≠ 0`) with
   `∂_j(x^β) + k_j (x^β - (σ_j x)^β) / x_j`, and satisfies `T_i ∘ T_j = T_j ∘ T_i`.
3. **Explicit closed-form `d`-dimensional intertwining operator `V_k` and Dunkl kernel**:
   For every dimension `d` and nonnegative multiplicities `k : Fin d → Rat` (`∀ j, 0 ≤ k j`),
   the tensor-product operator `dunklVMV k` satisfies `V_k(1) = 1`, preserves homogeneous
   components, intertwines `T_j ∘ V_k = V_k ∘ ∂_j`, is bijective, is the **unique** linear
   homogeneity-preserving operator with `U(1) = 1` and `T_j ∘ U = U ∘ ∂_j`, agrees with
   the 1D integral formula `dunklIntertwining1D` on all univariate polynomials when `d = 1`,
   and maps the exponential series `expCoeff z` to the Dunkl kernel `dunklKernel k z`
   satisfying the exact eigenvalue equation `T_j (dunklKernel k z) = z_j • dunklKernel k z`.
-/

/-- Natural-number factorial `n!`. -/
def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

/-- Natural-number power in `Rat`. -/
def powRat (x : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => x * powRat x n

/-- Product of a list of rational numbers. -/
def listProdRat : List Rat → Rat
  | [] => 1
  | x :: xs => x * listProdRat xs

/-- Sum of a list of natural numbers. -/
def listSumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSumNat xs

/-- Evaluation of a univariate polynomial (coefficient list `[a_0, a_1, …]`) at `x`. -/
def evalPoly1 : List Rat → Rat → Rat
  | [], _ => 0
  | a :: ps, x => a + x * evalPoly1 ps x

/-- Addition of univariate polynomials. -/
def polyAdd1 : List Rat → List Rat → List Rat
  | [], q => q
  | p, [] => p
  | a :: ps, b :: qs => (a + b) :: polyAdd1 ps qs

/-- Scalar multiplication of a univariate polynomial. -/
def polyScale1 (c : Rat) (p : List Rat) : List Rat :=
  p.map (fun a => c * a)

/-- Multiplication of univariate polynomials. -/
def polyMul1 : List Rat → List Rat → List Rat
  | [], _ => []
  | a :: ps, q => polyAdd1 (polyScale1 a q) (0 :: polyMul1 ps q)

/-- Natural-number power of a univariate polynomial. -/
def polyPow1 (p : List Rat) : Nat → List Rat
  | 0 => [1]
  | n + 1 => polyMul1 p (polyPow1 p n)

/-- Helper for formal derivative of a univariate polynomial starting at degree `k`. -/
def derivPoly1Aux (k : Nat) : List Rat → List Rat
  | [] => []
  | a :: ps => ((k : Rat) * a) :: derivPoly1Aux (k + 1) ps

/-- Formal derivative `p'(t)` of a univariate polynomial `p(t)`. -/
def derivPoly1 : List Rat → List Rat
  | [] => []
  | _ :: ps => derivPoly1Aux 1 ps

/-- Helper for substitution `t ↦ x * t` starting at degree `k`. -/
def polySubstScale1Aux (x : Rat) (k : Nat) : List Rat → List Rat
  | [] => []
  | a :: ps => (a * powRat x k) :: polySubstScale1Aux x (k + 1) ps

/-- Substitution `p(x * t)` of a univariate polynomial `p(t)`. -/
def polySubstScale1 (x : Rat) (p : List Rat) : List Rat :=
  polySubstScale1Aux x 0 p

/-- The monomial `t^n` as a univariate polynomial. -/
def monomial1 (n : Nat) : List Rat :=
  List.replicate n 0 ++ [1]

/-- Helper for definite integral `∫_{-1}^1 p(t) dt` starting at degree `k`. -/
def intMinusOneOneAux (k : Nat) : List Rat → Rat
  | [] => 0
  | a :: ps =>
      (if k % 2 = 0 then (2 : Rat) * a / ((k + 1 : Nat) : Rat) else 0) +
        intMinusOneOneAux (k + 1) ps

/-- Exact definite integral `∫_{-1}^1 p(t) dt` of a univariate polynomial `p`. -/
def intMinusOneOne (p : List Rat) : Rat :=
  intMinusOneOneAux 0 p

/-- Unnormalized 1D Dunkl probability density `(1 - t)^(k - 1) * (1 + t)^k`. -/
def dunklWeightPoly (k : Nat) : List Rat :=
  polyMul1 (polyPow1 [1, -1] (k - 1)) (polyPow1 [1, 1] k)

/-- Explicit 1D Dunkl intertwining eigenvalue on `x^n`:
    `c_n(κ) = ∏_{j=0}^{⌊(n+1)/2⌋ - 1} (2j + 1) / (2j + 1 + 2κ)`. -/
def dunklCoeff1D (κ : Rat) (n : Nat) : Rat :=
  listProdRat ((List.range ((n + 1) / 2)).map (fun j =>
    ((2 * j + 1 : Nat) : Rat) / (((2 * j + 1 : Nat) : Rat) + 2 * κ)))

/-- Explicit 1D Dunkl intertwining integral operator on `ℚ[t]` for integer `k ≥ 1`. -/
def dunklIntertwining1D (k : Nat) (p : List Rat) (x : Rat) : Rat :=
  intMinusOneOne (polyMul1 (polySubstScale1 x p) (dunklWeightPoly k)) /
    intMinusOneOne (dunklWeightPoly k)

/-- Eigenvalue factor `m + (2κ if m is odd else 0)` of the 1D Dunkl operator on `x^m`. -/
def dunklFactor (κ : Rat) (m : Nat) : Rat :=
  (m : Rat) + if m % 2 = 1 then 2 * κ else 0

/-- Increment the `j`-th exponent of a multi-index `α : Fin d → Nat`. -/
def incAt {d : Nat} (α : Fin d → Nat) (j : Fin d) : Fin d → Nat :=
  fun i => if i = j then α i + 1 else α i

/-- Decrement the `j`-th exponent of a multi-index `α : Fin d → Nat`. -/
def decAt {d : Nat} (α : Fin d → Nat) (j : Fin d) : Fin d → Nat :=
  fun i => if i = j then α i - 1 else α i

/-- Reflection `σ_j` negating the `j`-th coordinate of `x : Fin d → Rat`. -/
def flipAt {d : Nat} (x : Fin d → Rat) (j : Fin d) : Fin d → Rat :=
  fun i => if i = j then -x i else x i

/-- Evaluation of the monomial `x^β` at `x : Fin d → Rat`. -/
def evalMonomial {d : Nat} (x : Fin d → Rat) (β : Fin d → Nat) : Rat :=
  listProdRat ((List.finRange d).map (fun i => powRat (x i) (β i)))

/-- Total degree `∑_{j=0}^{d-1} α_j` of a multi-index `α : Fin d → Nat`. -/
def totalDeg {d : Nat} (α : Fin d → Nat) : Nat :=
  listSumNat ((List.finRange d).map α)

/-- The constant polynomial `1` in `d` variables (as a coefficient function). -/
def mvOne {d : Nat} : (Fin d → Nat) → Rat :=
  fun α => if totalDeg α = 0 then 1 else 0

/-- Homogeneity of degree `m` for a formal multivariate polynomial/series `P`. -/
def IsHomog (d m : Nat) (P : (Fin d → Nat) → Rat) : Prop :=
  ∀ α : Fin d → Nat, totalDeg α ≠ m → P α = 0

/-- Partial derivative `∂_j` on formal `d`-variable power series / polynomials. -/
def pderivMV {d : Nat} (j : Fin d) (P : (Fin d → Nat) → Rat) : (Fin d → Nat) → Rat :=
  fun α => ((α j + 1 : Nat) : Rat) * P (incAt α j)

/-- `j`-th Dunkl operator `T_j` for the reflection group `ℤ₂^d`. -/
def dunklOpMV {d : Nat} (k : Fin d → Rat) (j : Fin d) (P : (Fin d → Nat) → Rat) :
    (Fin d → Nat) → Rat :=
  fun α => dunklFactor (k j) (α j + 1) * P (incAt α j)

/-- Tensor-product Dunkl eigenvalue `∏_{j=0}^{d-1} c_{α_j}(k_j)` on `x^α`. -/
def dunklCoeffMV {d : Nat} (k : Fin d → Rat) (α : Fin d → Nat) : Rat :=
  listProdRat ((List.finRange d).map (fun j => dunklCoeff1D (k j) (α j)))

/-- Explicit `d`-dimensional `ℤ₂^d` Dunkl intertwining operator `V_k`. -/
def dunklVMV {d : Nat} (k : Fin d → Rat) (P : (Fin d → Nat) → Rat) : (Fin d → Nat) → Rat :=
  fun α => dunklCoeffMV k α * P α

/-- Coefficient function of the exponential power series `e^{⟨x, z⟩}`. -/
def expCoeff {d : Nat} (z : Fin d → Rat) (α : Fin d → Nat) : Rat :=
  listProdRat ((List.finRange d).map (fun j =>
    powRat (z j) (α j) / ((natFact (α j) : Nat) : Rat)))

/-- Explicit Dunkl kernel `K_k(x, z) = V_k(e^{⟨·, z⟩})(x)` as a formal power series. -/
def dunklKernel {d : Nat} (k : Fin d → Rat) (z : Fin d → Rat) : (Fin d → Nat) → Rat :=
  dunklVMV k (expCoeff z)

/-- Embed a univariate polynomial `p` into `1`-variable coefficient functions and evaluate
    `dunklVMV` at `x`. -/
def evalDunklV1 (κ : Rat) (p : List Rat) (x : Rat) : Rat :=
  evalPoly1 ((List.range p.length).zipWith (fun n a => dunklCoeff1D κ n * a) p) x

/-- Main theorem for MathOverflow 95942: Fundamental Theorem of Calculus for the 1D
    polynomial integral, explicit 1D Dunkl integral formula (Dunkl 1991), pointwise
    verification and commutativity of `ℤ₂^d` Dunkl operators, explicit closed-form
    `d`-dimensional intertwining operator `V_k` (normalization, homogeneity, intertwining,
    bijectivity, uniqueness), 1D integral-algebraic agreement on all polynomials, and
    the exact Dunkl kernel eigenvalue equation `T_j K_k(·, z) = z_j K_k(·, z)`. -/
theorem main :
    (∀ p : List Rat,
      intMinusOneOne (derivPoly1 p) = evalPoly1 p 1 - evalPoly1 p (-1)) ∧
    (∀ (k : Nat), 1 ≤ k →
      (∀ t : Rat, -1 ≤ t → t ≤ 1 → 0 ≤ evalPoly1 (dunklWeightPoly k) t) ∧
      0 < intMinusOneOne (dunklWeightPoly k) ∧
      (∀ x : Rat, dunklIntertwining1D k [1] x = 1) ∧
      (∀ (n : Nat) (x : Rat),
        dunklIntertwining1D k (monomial1 n) x = dunklCoeff1D (k : Rat) n * powRat x n)) ∧
    (∀ (d : Nat) (k : Fin d → Rat) (j : Fin d) (β : Fin d → Nat) (x : Fin d → Rat),
      x j ≠ 0 →
      dunklFactor (k j) (β j) * (if 0 < β j then evalMonomial x (decAt β j) else 0) =
        ((β j : Nat) : Rat) * (if 0 < β j then evalMonomial x (decAt β j) else 0) +
          k j * (evalMonomial x β - evalMonomial (flipAt x j) β) / x j) ∧
    (∀ (d : Nat) (k : Fin d → Rat) (i j : Fin d) (P : (Fin d → Nat) → Rat),
      dunklOpMV k i (dunklOpMV k j P) = dunklOpMV k j (dunklOpMV k i P)) ∧
    (∀ (d : Nat) (k : Fin d → Rat), (∀ j, 0 ≤ k j) →
      dunklVMV k mvOne = mvOne ∧
      (∀ (m : Nat) (P : (Fin d → Nat) → Rat),
        IsHomog d m P → IsHomog d m (dunklVMV k P)) ∧
      (∀ (j : Fin d) (P : (Fin d → Nat) → Rat),
        dunklOpMV k j (dunklVMV k P) = dunklVMV k (pderivMV j P)) ∧
      ((∀ P Q, dunklVMV k P = dunklVMV k Q → P = Q) ∧ (∀ Q, ∃ P, dunklVMV k P = Q)) ∧
      (∀ U : ((Fin d → Nat) → Rat) → ((Fin d → Nat) → Rat),
        (∀ P Q α, U (fun β => P β + Q β) α = U P α + U Q α) →
        (∀ c P α, U (fun β => c * P β) α = c * U P α) →
        U mvOne = mvOne →
        (∀ m P, IsHomog d m P → IsHomog d m (U P)) →
        (∀ j P, dunklOpMV k j (U P) = U (pderivMV j P)) →
        ∀ m P, IsHomog d m P → U P = dunklVMV k P)) ∧
    (∀ (k : Nat), 1 ≤ k →
      ∀ (p : List Rat) (x : Rat),
        evalDunklV1 (k : Rat) p x = dunklIntertwining1D k p x) ∧
    (∀ (d : Nat) (k : Fin d → Rat), (∀ j, 0 ≤ k j) →
      ∀ (z : Fin d → Rat) (j : Fin d) (α : Fin d → Nat),
        dunklOpMV k j (dunklKernel k z) α = z j * dunklKernel k z α) := by
  sorry

end OMA.S_mo_95942
