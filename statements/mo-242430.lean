import Mathlib.Logic.Basic

/-!
# Problem mo-242430: Lifting points via étale morphism of adic spaces

Consider an étale morphism `f : X → Y` of affinoid Tate adic spaces over
`(ℚ_p, ℤ_p)`, reduced locally by Huber's theorem to `B = A⟨X₁, ..., X_n⟩/(f₁, ..., f_n)`
with Jacobian determinant a unit in `B`. Given a `(K, K⁺)`-point `u` of `Y`
lifting to `x` in `X`, we construct the explicit non-archimedean neighborhood `U`
of `u` on which every `(K, K⁺)`-point lifts uniquely to `X` near `x`, and prove
its radius is sharp.

We formalize this from first principles via concrete polynomials over `ℤ`
(representing `B = A[X]/(P(a, X))` over `A = ℤ[a]`):

1. **Exact Polynomial Taylor Expansion Theorem (arbitrary degree)**:
   For every univariate polynomial `P : List Int` and `x, h : Int`,
   `P(x + h) = P(x) + h · P'(x) + h² · q` for some `q : Int`.
2. **Constructive Non-Archimedean Étale Neighborhood Lifting & Uniqueness**:
   Suppose `P(a, X) ∈ ℤ[a][X]` (represented as `List (List Int)`), `p ≥ 2`,
   `P(a₀, x₀) = 0`, and the Jacobian `P_X(a₀, x₀) = p^e · u` is a unit of
   valuation `e` (`∃ w, p ∣ (u * w - 1)`). Define the explicit neighborhood
   `U = {a' | p^(2e + 1) ∣ (a' - a₀)}`. Then for every `a' ∈ U`:
   - **(Stepwise Hensel-Newton Lift)** For every precision `k : Nat`, any
     approximate lift `x` with `p^(e+1) ∣ (x - x₀)` and `p^(2e+1+k) ∣ P(a', x)`
     refines to `x'` with `p^(e+1+k) ∣ (x' - x)` and `p^(2e+1+(k+1)) ∣ P(a', x')`.
   - **(All-Precision Existence)** For every `k : Nat`, there exists `x_k` with
     `p^(e+1) ∣ (x_k - x₀)` and `p^(2e+1+k) ∣ P(a', x_k)`.
   - **(Local Uniqueness)** Any two lifts `x, y` with `p^(e+1) ∣ (x - x₀)`,
     `p^(e+1) ∣ (y - x₀)`, and `p^(2e+1+k) ∣ P(a', x), P(a', y)` agree modulo
     `p^(e+1+k)`.
3. **Sharpness of the Neighborhood Radius `p^(2e + 1)`**:
   For the étale cover `P(a, X) = X² - a` at `p = 2, a₀ = 1, x₀ = 1`, we have
   `P(1, 1) = 0` and `P_X(1, 1) = 2 = 2¹ · 1` (`e = 1`), so `U = {a' | 8 ∣ (a' - 1)}`
   lifts to every precision `2^(3+k)`, whereas at radius `2^(2e) = 4` the point
   `a' = 5` (`4 ∣ (5 - 1)`) admits no solution to `8 ∣ (x² - 5)`.
-/

namespace OMA.S_mo_242430

/-- Addition of univariate integer polynomials represented by coefficient lists
(lowest degree first). -/
def polyAdd : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

/-- Evaluation of a univariate integer polynomial `P(x)` via Horner's rule. -/
def eval1 : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * eval1 cs x

/-- Formal derivative `P'(X)` of a univariate integer polynomial. -/
def deriv1 : List Int → List Int
  | [] => []
  | _ :: cs => polyAdd cs (0 :: deriv1 cs)

/-- Evaluation of a bivariate polynomial `P(a, x) = ∑ᵢ Pᵢ(a) xⁱ` represented as
a list of `a`-polynomials (lowest `x`-degree first). -/
def eval2 : List (List Int) → Int → Int → Int
  | [], _, _ => 0
  | p :: ps, a, x => eval1 p a + x * eval2 ps a x

/-- Specialize the parameter `a` in `P(a, X) ∈ ℤ[a][X]` to obtain a univariate
polynomial in `X`. -/
def specA (P : List (List Int)) (a : Int) : List Int :=
  P.map (fun p => eval1 p a)

/-- Integer power `p^n`. -/
def intPow (p : Int) : Nat → Int
  | 0 => 1
  | n + 1 => p * intPow p n

/-- Explicit étale cover polynomial `P(a, X) = X² - a` in `ℤ[a][X]`. -/
def sqCoverPoly : List (List Int) :=
  [[0, -1], [], [1]]

theorem main :
    -- (1) Exact arbitrary-degree Taylor expansion for integer polynomials.
    (∀ P : List Int, ∀ x h : Int,
      ∃ q : Int, eval1 P (x + h) = eval1 P x + h * eval1 (deriv1 P) x + h * h * q) ∧
    -- (2) Constructive non-archimedean étale neighborhood lifting & uniqueness:
    --     on `U = {a' | p^(2e+1) ∣ (a' - a₀)}`, every `a' ∈ U` lifts step-by-step
    --     and uniquely to all precisions `p^(2e+1+k)`.
    (∀ P : List (List Int), ∀ p a₀ x₀ u w : Int, ∀ e : Nat,
      2 ≤ p →
      eval2 P a₀ x₀ = 0 →
      eval1 (deriv1 (specA P a₀)) x₀ = intPow p e * u →
      p ∣ (u * w - 1) →
      ∀ a' : Int, intPow p (2 * e + 1) ∣ (a' - a₀) →
        -- (a) Stepwise Hensel-Newton refinement
        (∀ k : Nat, ∀ x : Int,
          intPow p (e + 1) ∣ (x - x₀) →
          intPow p (2 * e + 1 + k) ∣ eval2 P a' x →
          ∃ x' : Int,
            intPow p (e + 1 + k) ∣ (x' - x) ∧
            intPow p (2 * e + 1 + (k + 1)) ∣ eval2 P a' x') ∧
        -- (b) All-precision existence of lifted points
        (∀ k : Nat, ∃ x : Int,
          intPow p (e + 1) ∣ (x - x₀) ∧
          intPow p (2 * e + 1 + k) ∣ eval2 P a' x) ∧
        -- (c) Local uniqueness modulo `p^(e+1+k)`
        (∀ k : Nat, ∀ x y : Int,
          intPow p (e + 1) ∣ (x - x₀) →
          intPow p (e + 1) ∣ (y - x₀) →
          intPow p (2 * e + 1 + k) ∣ eval2 P a' x →
          intPow p (2 * e + 1 + k) ∣ eval2 P a' y →
          intPow p (e + 1 + k) ∣ (x - y))) ∧
    -- (3) Sharpness of the neighborhood radius `p^(2e+1)` on `X² - a = 0` at `p = 2, e = 1`:
    --     `a' ≡ 1 (mod 8)` lifts to all precisions, whereas `a' = 5 ≡ 1 (mod 4)` does not.
    (eval2 sqCoverPoly 1 1 = 0 ∧
      eval1 (deriv1 (specA sqCoverPoly 1)) 1 = intPow 2 1 * 1 ∧
      (2 : Int) ∣ (1 * 1 - 1) ∧
      (intPow 2 2 ∣ ((5 : Int) - 1)) ∧
      (∀ x : Int, ¬ (intPow 2 3 ∣ eval2 sqCoverPoly 5 x))) := by
  sorry

end OMA.S_mo_242430
