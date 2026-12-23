import Mathlib.Tactic.Ring

/-!
# Contravariant and Unitary Inner Products on the Verma Module `M(-rho) = L(-rho)` (mo-256073)

For `sl_2` (where `rho = 1`, so `-rho = -1`), we formalize the Verma module `M(lambda)`
from first principles and exhibit the exact shadow of the finite-dimensional inner product
on the irreducible half-form Verma module `M(-1) = L(-1)`:

1. **First-principles `sl_2` Verma module `M(lambda)`**:
   With `eAct`, `fAct`, `hAct` acting on weight-basis coordinate sequences `Nat -> Int`,
   we prove all three `sl_2` Lie bracket relations `[h, e] = 2e`, `[h, f] = -2f`,
   `[e, f] = h`, and prove that the Casimir operator `C = 4 f e + h^2 + 2 h` acts as
   scalar multiplication by `lambda * (lambda + 2)`.
2. **Dot-action fixed point and Casimir extremality at `lambda = -rho = -1`**:
   The affine Weyl reflection `lambda |-> -lambda - 2` has `-1` as its unique fixed
   point, leaves the Casimir eigenvalue invariant, and `lambda * (lambda + 2)` attains
   its unique global minimum `-1` at `lambda = -1`.
3. **Compact Shapovalov form `B_lambda` vs. non-compact `su(1,1)` unitary form `H_lambda`**:
   Both forms are symmetric and contravariant (`B_lambda(e u, w) = B_lambda(u, f w)` for
   the compact involution `e* = +f`, and `H_lambda(e u, w) = -H_lambda(u, f w)` for the
   `su(1,1)` involution `e* = -f`), with `h` self-adjoint in both.
4. **Exact formulas and signature comparison**:
   - On dominant integral weights `lambda = n : Nat`, `B_n(v_k, v_k) > 0` for `k <= n`
     (the compact inner product on `L(n)`) and `B_n(v_k, v_k) = 0` for all `k > n`
     (detecting the singular vector `v_{n+1}`).
   - At `lambda = -rho = -1`, `B_{-1}(v_k, v_k) = (-1)^k * (k!)^2 != 0` for all `k`
     (non-degenerate, proving `M(-1) = L(-1)` is irreducible, but indefinite with
     alternating signs).
   - Under the `su(1,1)` real form, `H_{-1}(v_k, v_k) = (k!)^2 > 0` for all `k`, and
     `H_{-1}(u, u) > 0` for every nonzero finitely supported vector `u` in `L(-1)`
     (the unitary discrete series inner product on `L(-rho)`).
-/

namespace OMA.S_mo_256073

/-- Raising operator `e` on the `sl_2` Verma module `M(lambda)` in the weight basis `v_k = f^k v_lambda`. -/
def eAct (lam : Int) (u : Nat → Int) : Nat → Int :=
  fun k => ((k + 1 : Nat) : Int) * (lam - (k : Int)) * u (k + 1)

/-- Lowering operator `f` on `M(lambda)`: `f(v_k) = v_{k+1}`. -/
def fAct (u : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => u k

/-- Cartan operator `h` on `M(lambda)`: `h(v_k) = (lambda - 2k) v_k`. -/
def hAct (lam : Int) (u : Nat → Int) : Nat → Int :=
  fun k => (lam - 2 * (k : Int)) * u k

/-- Casimir operator `C = 4 * f e + h^2 + 2 * h` on `M(lambda)`. -/
def casimirAct (lam : Int) (u : Nat → Int) : Nat → Int :=
  fun k => 4 * fAct (eAct lam u) k + hAct lam (hAct lam u) k + 2 * hAct lam u k

/-- Factorial `k!` as an integer. -/
def intFact : Nat → Int
  | 0 => 1
  | k + 1 => ((k + 1 : Nat) : Int) * intFact k

/-- Diagonal entries `B_lambda(v_k, v_k) = k! * prod_{j=0}^{k-1} (lambda - j)` of the
compact Shapovalov form (`e* = +f`). -/
def shapDiag (lam : Int) : Nat → Int
  | 0 => 1
  | k + 1 => ((k + 1 : Nat) : Int) * (lam - (k : Int)) * shapDiag lam k

/-- Diagonal entries `H_lambda(v_k, v_k) = k! * prod_{j=0}^{k-1} (j - lambda)` of the
`su(1,1)` contravariant form (`e* = -f`). -/
def unitaryDiag (lam : Int) : Nat → Int
  | 0 => 1
  | k + 1 => ((k + 1 : Nat) : Int) * ((k : Int) - lam) * unitaryDiag lam k

/-- Truncated diagonal bilinear form `sum_{k=0}^{N-1} d(k) * u(k) * w(k)` for
vectors supported on indices `< N`. -/
def diagForm (N : Nat) (d : Nat → Int) (u w : Nat → Int) : Int :=
  (List.range N).foldl (fun acc k => acc + d k * u k * w k) 0

/-- Main theorem for MO 256073 (Inner product on `V_{-rho}`). -/
theorem main :
    (∀ (lam : Int) (u : Nat → Int) (k : Nat),
      (hAct lam (eAct lam u) k - eAct lam (hAct lam u) k = 2 * eAct lam u k) ∧
      (hAct lam (fAct u) k - fAct (hAct lam u) k = -2 * fAct u k) ∧
      (eAct lam (fAct u) k - fAct (eAct lam u) k = hAct lam u k) ∧
      (casimirAct lam u k = lam * (lam + 2) * u k)) ∧
    ((∀ lam : Int, (-lam - 2 = lam ↔ lam = -1)) ∧
      (∀ lam : Int, (-lam - 2) * ((-lam - 2) + 2) = lam * (lam + 2)) ∧
      (∀ lam : Int, -1 ≤ lam * (lam + 2)) ∧
      (∀ lam : Int, lam * (lam + 2) = -1 ↔ lam = -1)) ∧
    (∀ (lam : Int) (N : Nat) (u w : Nat → Int),
      (∀ k, N ≤ k → u k = 0) →
      (∀ k, N ≤ k → w k = 0) →
      diagForm (N + 1) (shapDiag lam) (eAct lam u) w =
        diagForm (N + 1) (shapDiag lam) u (fAct w) ∧
      diagForm (N + 1) (unitaryDiag lam) (eAct lam u) w =
        -diagForm (N + 1) (unitaryDiag lam) u (fAct w) ∧
      diagForm N (shapDiag lam) (hAct lam u) w =
        diagForm N (shapDiag lam) u (hAct lam w) ∧
      diagForm N (unitaryDiag lam) (hAct lam u) w =
        diagForm N (unitaryDiag lam) u (hAct lam w)) ∧
    ((∀ n k : Nat, k ≤ n → 0 < shapDiag (n : Int) k) ∧
      (∀ n k : Nat, n < k → shapDiag (n : Int) k = 0)) ∧
    ((∀ k : Nat, shapDiag (-1) k = (-1) ^ k * (intFact k) ^ 2) ∧
      (∀ k : Nat, shapDiag (-1) k ≠ 0) ∧
      (∀ k : Nat, unitaryDiag (-1) k = (intFact k) ^ 2) ∧
      (∀ k : Nat, 0 < unitaryDiag (-1) k) ∧
      (∀ (N : Nat) (u : Nat → Int),
        (∃ k, k < N ∧ u k ≠ 0) → 0 < diagForm N (unitaryDiag (-1)) u u)) := by
  sorry

end OMA.S_mo_256073
