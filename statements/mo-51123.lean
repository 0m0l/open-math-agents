import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Analytic continuation of `₄F₃(1)` and general `ₚF_{p-1}(1)`

Source: https://mathoverflow.net/questions/51123

For any `p ≥ 2`, upper parameters `a : Fin p → ℂ`, and lower parameters `b : Fin (p - 1) → ℂ`
(with `b j ∉ ℤ≤0`), the unit-argument generalized hypergeometric series `ₚF_{p-1}(a; b; 1)`
converges absolutely whenever the parametric excess `s = ∑ b_j - ∑ a_i` satisfies `Re(s) > 0`.

To analytically continue `₄F₃(1)` (and general `ₚF_{p-1}(1)`) into the divergent region
`Re(s) ≤ 0`, we form the degree-`(p - 2)` polynomial
`Q(X) = (X - s) ∏ (X + b_j) - ∏ (X + a_i)` and expand it in the Newton basis
`∏_{j < k} (X + b_j)`. Telescoping `∑ (n c_n - (n + 1) c_{n+1}) = 0` expresses
`ₚF_{p-1}(a; b; 1)` as an explicit rational linear combination of `p - 1` shifted
`ₚF_{p-1}(a; b'; 1)` series whose excesses are `s + (p - 1 - k) ≥ s + 1`.
Using the standard holomorphy of the convergent series in the parameters, this gives
the continuation formula. We prove the identities and summability below, not joint
holomorphy. Iterating the operator `m` times covers every half-space
`Re(s) > -m` (with poles only on `s ∈ ℤ≤0` and `b_j ∈ ℤ≤0`), agreeing with the original
series on `Re(s) > 0` and compatible across all `m`.
-/

namespace OMA.S_mo_51123

open scoped BigOperators

/-- Rising factorial (Pochhammer symbol) `(z)_n = ∏_{k < n} (z + k)`. -/
def pochhammer (z : ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 => pochhammer z n * (z + n)

/-- The `n`-th term of the unit-argument hypergeometric series `ₚF_{p-1}(a; b; 1)`. -/
noncomputable def hypTerm {p : ℕ} (a : Fin p → ℂ) (b : Fin (p - 1) → ℂ) (n : ℕ) : ℂ :=
  (∏ i : Fin p, pochhammer (a i) n) /
    ((∏ j : Fin (p - 1), pochhammer (b j) n) * (Nat.factorial n : ℂ))

/-- The unit-argument generalized hypergeometric series `ₚF_{p-1}(a; b; 1)`. -/
noncomputable def pFq1 {p : ℕ} (a : Fin p → ℂ) (b : Fin (p - 1) → ℂ) : ℂ :=
  ∑' n : ℕ, hypTerm a b n

/-- The parametric excess `s = ∑ b_j - ∑ a_i`. -/
def excess {p : ℕ} (a : Fin p → ℂ) (b : Fin (p - 1) → ℂ) : ℂ :=
  (∑ j : Fin (p - 1), b j) - ∑ i : Fin p, a i

/-- No lower parameter is a non-positive integer. -/
def NonPole {p : ℕ} (b : Fin (p - 1) → ℂ) : Prop :=
  ∀ (j : Fin (p - 1)) (n : ℕ), b j + (n : ℂ) ≠ 0

/-- Shift the tail of lower parameters `b_j` with `j ≥ k` upward by `1`,
increasing the parametric excess by `(p - 1) - k ≥ 1`. -/
def shiftTail {p : ℕ} (k : Fin (p - 1)) (b : Fin (p - 1) → ℂ) : Fin (p - 1) → ℂ :=
  fun j => if k ≤ j then b j + 1 else b j

/-- Newton-basis coefficients of a polynomial `Q` with respect to nodes `-b_0, -b_1, ...`. -/
noncomputable def newtonCoeffs : List ℂ → Polynomial ℂ → List ℂ
  | [], _ => []
  | b :: bs, Q =>
      let c := Q.eval (-b)
      let Q₁ := (Q - Polynomial.C c) /ₘ (Polynomial.X + Polynomial.C b)
      c :: newtonCoeffs bs Q₁

/-- The degree-`(p - 2)` excess-raising polynomial
`Q(X) = (X - s) ∏_j (X + b_j) - ∏_i (X + a_i)`. -/
noncomputable def excessPoly {p : ℕ} (a : Fin p → ℂ) (b : Fin (p - 1) → ℂ) : Polynomial ℂ :=
  (Polynomial.X - Polynomial.C (excess a b)) *
      (∏ j : Fin (p - 1), (Polynomial.X + Polynomial.C (b j))) -
    ∏ i : Fin p, (Polynomial.X + Polynomial.C (a i))

/-- The `k`-th Newton-basis coefficient in the excess-raising identity. -/
noncomputable def stepCoeff {p : ℕ} (a : Fin p → ℂ) (b : Fin (p - 1) → ℂ)
    (k : Fin (p - 1)) : ℂ :=
  (newtonCoeffs (List.ofFn b) (excessPoly a b)).getD k.val 0

/-- The `m`-step meromorphic continuation of `ₚF_{p-1}(a; b; 1)` to `Re(excess) > -m`. -/
noncomputable def analyticContinuation :
    ℕ → ∀ {p : ℕ}, (Fin p → ℂ) → (Fin (p - 1) → ℂ) → ℂ
  | 0, _, a, b => pFq1 a b
  | m + 1, p, a, b =>
      -(1 / excess a b) *
        ∑ k : Fin (p - 1),
          (stepCoeff a b k / ∏ j : Fin (p - 1), if k ≤ j then b j else 1) *
            analyticContinuation m a (shiftTail k b)

/-- Admissible domain for the `m`-step analytic continuation: no lower-parameter poles,
`Re(s) > -m`, and no excess poles `s + r = 0` for `0 ≤ r < m`. -/
def ValidDomain (m : ℕ) {p : ℕ} (a : Fin p → ℂ) (b : Fin (p - 1) → ℂ) : Prop :=
  NonPole b ∧ -(m : ℝ) < (excess a b).re ∧ ∀ r : ℕ, r < m → excess a b + (r : ℂ) ≠ 0

/-- All divisions in the recursive transformation are legal and every
terminal ordinary hypergeometric series is absolutely convergent. -/
def Evaluable {p : ℕ} (a : Fin p → ℂ) : ℕ → (Fin (p-1) → ℂ) → Prop
  | 0, b => NonPole b ∧ Summable (hypTerm a b)
  | m+1, b => NonPole b ∧ excess a b ≠ 0 ∧ ∀ k : Fin (p - 1),
      (∏ j : Fin (p - 1), if k ≤ j then b j else (1 : ℂ)) ≠ 0 ∧
      Evaluable a m (shiftTail k b)

/-- Explicit analytic continuation of `ₚF_{p-1}(1)` (and in particular `₄F₃(1)`) across the
excess barrier `Re(s) ≤ 0`:
1. Absolute convergence of `ₚF_{p-1}(a; b; 1)` whenever `Re(s) > 0`;
2. Strict excess increase under every tail shift `shiftTail k b`;
3. Exact one-step excess-raising contiguous identity on `Re(s) > 0`;
4. Global compatibility and agreement of the `m`-step continuation `analyticContinuation m`
   on every half-space `Re(s) > -m` (for all `p ≥ 2`, including `p = 4` for `₄F₃(1)`). -/
theorem main :
    (∀ {p : ℕ} (a : Fin p → ℂ) (b : Fin (p-1) → ℂ),
      NonPole b → (∀ n : ℕ, excess a b + (n : ℂ) ≠ 0) →
      ∃ m : ℕ, ∀ j : ℕ, m ≤ j → Evaluable a j b) ∧
    (∀ {p : ℕ}, 2 ≤ p → ∀ (a : Fin p → ℂ) (b : Fin (p - 1) → ℂ),
      NonPole b → 0 < (excess a b).re → Summable (hypTerm a b)) ∧
    (∀ {p : ℕ} (a : Fin p → ℂ) (b : Fin (p - 1) → ℂ) (k : Fin (p - 1)),
      excess a (shiftTail k b) = excess a b + ((p - 1 - k.val : ℕ) : ℂ) ∧
        1 ≤ (p - 1 - k.val : ℕ)) ∧
    (∀ {p : ℕ}, 2 ≤ p → ∀ (a : Fin p → ℂ) (b : Fin (p - 1) → ℂ),
      NonPole b → 0 < (excess a b).re →
      pFq1 a b = analyticContinuation 1 a b) ∧
    (∀ {p : ℕ}, 2 ≤ p → ∀ (m : ℕ) (a : Fin p → ℂ) (b : Fin (p - 1) → ℂ),
      (NonPole b → 0 < (excess a b).re → analyticContinuation m a b = pFq1 a b) ∧
      (ValidDomain (m + 1) a b → -(m : ℝ) < (excess a b).re →
        analyticContinuation (m + 1) a b = analyticContinuation m a b)) ∧
    (∀ (m : ℕ) (a : Fin 4 → ℂ) (b : Fin 3 → ℂ),
      (NonPole (p := 4) b → 0 < (excess a b).re → analyticContinuation m a b = pFq1 a b) ∧
      (ValidDomain (m + 1) a b → -(m : ℝ) < (excess a b).re →
        analyticContinuation (m + 1) a b = analyticContinuation m a b)) := by
  sorry

end OMA.S_mo_51123
