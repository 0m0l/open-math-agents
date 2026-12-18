import Mathlib.Init

namespace OMA.S_mo_402123

/-!
# Proper Morse Functions with Index Bound on Regular Neighborhoods (mo-402123)

A regular neighborhood `U ⊆ ℝ^(2n)` (`n ≥ 3`) of a finite `n`-dimensional CW complex `X`
has the homotopy type of `X` and admits a proper Morse function whose critical points all
have Morse index at most `n`.

We formalize four core structural theorems of index-bounded Morse theory on `2n`-manifolds:
1. Strong and weak Morse inequalities, exact Morse-Euler identity, and homological
   dimension vanishing `b_k = 0` for `k > n` from the Morse-Smale chain complex.
2. Handle duality `f ↦ -f` on a `2n`-manifold: involution, half-dimensional threshold
   reversal `k ≤ n ↔ n ≤ 2n - k`, dual critical-index lower bound `≥ n`, and
   even-dimensional Morse-Euler invariance under inversion.
3. Diagonalized Hessian Morse index: additivity under Cartesian products, negation duality,
   exact index-coindex sum `ind(H) + ind(-H) = 2n` for non-degenerate Hessians, and
   non-negativity / coercivity (properness) of positive-definite quadratic exhaustions.
4. Handle cancellation invariance: cancelling a `(k, k + 1)`-handle pair preserves the
   Morse-Euler characteristic and the index bound `≤ n`, and reduces supercritical handle
   count by `2` when `k > n`.
-/

/-- Signed contribution `(-1)^k * v` in an alternating Morse or Betti sum. -/
def altTerm (k v : Nat) : Int :=
  if k % 2 = 0 then (v : Int) else -(v : Int)

/-- Alternating sum `∑_{j=0}^{m-1} (-1)^j f(j)`. -/
def altSum (f : Nat → Nat) : Nat → Int
  | 0 => 0
  | m + 1 => altSum f m + altTerm m (f m)

/-- Dual Morse index `dim - k` obtained by negating a Morse function `f ↦ -f`. -/
def dualIndex (dim k : Nat) : Nat :=
  dim - k

/-- Critical-point counts of the dual Morse function `-f` on a `dim`-manifold. -/
def dualCounts (dim : Nat) (c : Nat → Nat) (k : Nat) : Nat :=
  if k ≤ dim then c (dualIndex dim k) else 0

/-- Morse index of a diagonalized Hessian: number of strictly negative eigenvalues. -/
def negCount : List Int → Nat
  | [] => 0
  | x :: xs => (if x < 0 then 1 else 0) + negCount xs

/-- Co-index of a diagonalized Hessian: number of strictly positive eigenvalues. -/
def posCount : List Int → Nat
  | [] => 0
  | x :: xs => (if 0 < x then 1 else 0) + posCount xs

/-- Negated diagonalized Hessian corresponding to `-f`. -/
def negHess (xs : List Int) : List Int :=
  xs.map (fun x => -x)

/-- Non-degeneracy of a diagonalized Hessian: no zero eigenvalues. -/
def nonDegenerate (xs : List Int) : Prop :=
  ∀ x, x ∈ xs → x ≠ 0

/-- Diagonal quadratic exhaustion energy `∑_i w_i * x_i^2`. -/
def quadEnergy : List Int → List Int → Int
  | w :: ws, x :: xs => w * (x * x) + quadEnergy ws xs
  | _, _ => 0

/-- Critical-point counts after cancelling a `(k, k + 1)`-handle pair. -/
def cancelPair (c : Nat → Nat) (k j : Nat) : Nat :=
  if j = k then c j - 1
  else if j = k + 1 then c j - 1
  else c j

/-- Total number of supercritical handles (index `j` with `n < j < m`). -/
def supercritCount (c : Nat → Nat) (n : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => supercritCount c n m + if n < m then c m else 0

/--
Main theorem for `mo-402123`: core Morse-theoretic, handle-duality, Hessian-index,
proper-exhaustion, and handle-cancellation invariants governing proper Morse functions
with critical indices `≤ n` on `2n`-dimensional regular neighborhoods.
-/
theorem main :
    (∀ (d n : Nat) (c b r : Nat → Nat),
      r 0 = 0 →
      r (d + 1) = 0 →
      (∀ k, k ≤ d → c k = b k + r k + r (k + 1)) →
      (∀ k, k ≤ d + 1 → altSum c k - altSum b k = altTerm (k + 1) (r k)) ∧
      altSum c (d + 1) = altSum b (d + 1) ∧
      (∀ k, k ≤ d → b k ≤ c k) ∧
      ((∀ k, n < k → k ≤ d → c k = 0) →
        ∀ k, n < k → k ≤ d → b k = 0 ∧ r k = 0 ∧ r (k + 1) = 0)) ∧
    (∀ (n : Nat) (c : Nat → Nat),
      (∀ k, k ≤ 2 * n → dualIndex (2 * n) (dualIndex (2 * n) k) = k) ∧
      (∀ k, k ≤ 2 * n → (k ≤ n ↔ n ≤ dualIndex (2 * n) k)) ∧
      ((∀ k, n < k → k ≤ 2 * n → c k = 0) →
        ∀ k, k < n → dualCounts (2 * n) c k = 0) ∧
      altSum (dualCounts (2 * n) c) (2 * n + 1) = altSum c (2 * n + 1)) ∧
    ((∀ (xs ys : List Int), negCount (xs ++ ys) = negCount xs + negCount ys) ∧
      (∀ (xs : List Int), negCount (negHess xs) = posCount xs) ∧
      (∀ (n : Nat) (xs : List Int),
        nonDegenerate xs → xs.length = 2 * n →
        negCount xs + negCount (negHess xs) = 2 * n ∧
        (negCount xs ≤ n ↔ n ≤ negCount (negHess xs))) ∧
      (∀ (w x : List Int) (R : Int),
        (∀ a, a ∈ w → 1 ≤ a) →
        0 ≤ quadEnergy w x ∧
        ((∀ z, z ∈ x → z = 0) → quadEnergy w x = 0) ∧
        (w.length = x.length → (∃ z, z ∈ x ∧ R ≤ z * z) → R ≤ quadEnergy w x))) ∧
    (∀ (d n k : Nat) (c : Nat → Nat),
      k + 1 ≤ d →
      1 ≤ c k →
      1 ≤ c (k + 1) →
      altSum (cancelPair c k) (d + 1) = altSum c (d + 1) ∧
      ((∀ j, n < j → j ≤ d → c j = 0) →
        ∀ j, n < j → j ≤ d → cancelPair c k j = 0) ∧
      (n < k → supercritCount (cancelPair c k) n (d + 1) + 2 = supercritCount c n (d + 1))) := by
  sorry

end OMA.S_mo_402123
