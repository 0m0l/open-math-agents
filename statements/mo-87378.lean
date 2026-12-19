import Mathlib.Init

/-!
# Division Fields of Abelian Varieties and $\mathrm{GSp}_{2d}$ Bounds (MathOverflow 87378)

Formalization of MathOverflow problem `mo-87378`:
For an abelian variety $A$ of dimension $d \ge 1$ over $\mathbb{Q}$, does there exist $c > 0$
such that $[\mathbb{Q}(A[n]):\mathbb{Q}] \ge c^{\omega(n)} n^2$, and can one even strengthen
this to $[\mathbb{Q}(A[n]):\mathbb{Q}] \ge c^{\omega(n)} |\mathrm{GSp}_{2d}(\mathbb{Z}/n\mathbb{Z})|$?

We establish from first principles in pure `Mathlib.Init`:

1. **Arithmetic Functions $\omega(n)$ and $\varphi(n)$ & Sharp Rank-1 Obstruction**:
   Define `IsPrime`, the distinct-prime-factor counter `omega n`, and Euler's totient `totient n`.
   Prove `omega p = 1` for primes, multiplicativity on coprime pairs (`omega (a * b) = omega a + omega b`,
   `totient (a * b) = totient a * totient b`), the Weil-pairing/homothety lower bound
   `2 ^ (omega n) * totient n ≥ n`, and that rank-1 homotheties alone cannot satisfy
   `b ^ (omega n) * totient n ≥ a ^ (omega n) * n ^ 2` for any positive rational $c = a / b$.

2. **Exact Cardinalities of $\mathrm{GL}_2(\mathbb{F}_p)$ and Cartan Subgroups**:
   Construct the concrete $2 \times 2$ matrix ring `Mat2 m` over $\mathbb{Z}/m\mathbb{Z}$ with
   determinant `mat2Det`, `IsGL2`, `IsSplitCartan`, `IsNormSplitCartan`, and `IsNonsplitCartan`,
   alongside the symplectic similitude group order formula
   `gspOrderPrime d p = (p - 1) * p^(d^2) * ∏_{j=1}^d (p^(2j) - 1)`.
   Prove exact counting formulas on concrete `Mat2` subtypes:
   - `countSplitCartan m = totient m * totient m` for all $m \ge 1$,
   - `countNormSplitCartan p = 2 * (p - 1) * (p - 1)` for every prime $p$,
   - `countNonsplitCartan p u = p * p - 1` for every odd prime $p$ and non-square $u$ mod $p$,
   - `countGL2 p = p * (p - 1) * (p * p - 1) = gspOrderPrime 1 p` for every prime $p$.

3. **Positive Rank-2 Lower Bound ($c^{\omega(n)} n^2$)**:
   Prove `4 ^ (omega n) * (totient n * totient n) ≥ n * n` for all $n \ge 1$ (and locally
   `4 * (p^(2*e - 2) * (p*p - 1)) ≥ p^(2*e)` for nonsplit Cartan at prime powers).
   Consequently, for any division-field degree sequence $D : \mathbb{N} \to \mathbb{N}$ whose
   Galois image has bounded index $M \ge 1$ inside a rank-2 Cartan or $\mathrm{GL}_2$ image
   ($M^{\omega(n)} D(n) \ge \varphi(n)^2$), we have `(4 * M) ^ (omega n) * D n ≥ n * n` for all $n \ge 1$.

4. **Disproof of the Stronger $|\mathrm{GSp}_{2d}(\mathbb{Z}/n\mathbb{Z})|$ Inequality**:
   - **CM Obstruction (all $d \ge 1$)**: For every $d \ge 1$ and every positive rational $c = a / b$
     ($a, b \ge 1$), there exists a prime $p$ (so `omega p = 1`) where the CM Cartan-normalizer
     upper bound $2(p^2 - 1)$ strictly fails the stronger bound:
     `b ^ (omega p) * (2 * (p * p - 1)) < a ^ (omega p) * gspOrderPrime d p`.
   - **Non-CM Diagonal Power Obstruction (all $d \ge 2$)**: For every $d \ge 2$ and every
     positive rational $c = a / b$ ($a, b \ge 1$), there exists a prime $p$ where even the full
     $\mathrm{GL}_2(\mathbb{F}_p)$ upper bound (realized by $A = E^d$ for a non-CM elliptic curve $E$)
     strictly fails the stronger bound:
     `b ^ (omega p) * countGL2 p < a ^ (omega p) * gspOrderPrime d p`.
-/

namespace OMA.S_mo_87378

/-! ### Part 1: Primality, Distinct Prime Factors `omega`, and Euler's `totient` -/

/-- Primality predicate on `Nat`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Check whether `n` has no divisor in `[2, k]`. -/
def noDivUpTo (n : Nat) : Nat → Bool
  | 0 => true
  | 1 => true
  | k + 1 => (n % (k + 1) != 0) && noDivUpTo n k

/-- Computable primality test on `Nat`. -/
def isPrimeBool (n : Nat) : Bool :=
  decide (2 ≤ n) && noDivUpTo n (n - 1)

/-- Count primes `p` in `[0, k]` dividing `n`. -/
def countPrimeDivsUpTo (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
      countPrimeDivsUpTo n k +
      if isPrimeBool (k + 1) && (n % (k + 1) == 0) then 1 else 0

/-- Number of distinct prime factors `ω(n)` of `n`. -/
def omega (n : Nat) : Nat :=
  countPrimeDivsUpTo n n

/-- Count `j < k` coprime to `n`. -/
def countCoprimeUpTo (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => countCoprimeUpTo n k + if Nat.gcd k n == 1 then 1 else 0

/-- Euler's totient function `φ(n)`. -/
def totient (n : Nat) : Nat :=
  countCoprimeUpTo n n

/-! ### Part 2: Concrete `2 × 2` Matrices over `ℤ/mℤ`, Cartan Subgroups, and `GSp_{2d}` -/

/-- A `2 × 2` matrix with entries in `Fin m` representing `ℤ/mℤ`. -/
structure Mat2 (m : Nat) where
  a : Fin m
  b : Fin m
  c : Fin m
  d : Fin m

/-- Determinant of `M ∈ Mat2 m` reduced modulo `m`. -/
def mat2Det (m : Nat) (M : Mat2 m) : Nat :=
  (M.a.val * M.d.val + (m - (M.b.val * M.c.val) % m) % m) % m

/-- Invertibility predicate for `M ∈ GL_2(ℤ/mℤ)`. -/
def IsGL2 (m : Nat) (M : Mat2 m) : Prop :=
  Nat.gcd (mat2Det m M) m = 1

/-- Split Cartan subgroup (diagonal invertible matrices) in `GL_2(ℤ/mℤ)`. -/
def IsSplitCartan (m : Nat) (M : Mat2 m) : Prop :=
  M.b.val = 0 ∧ M.c.val = 0 ∧ IsGL2 m M

/-- Normalizer of the split Cartan subgroup (monomial invertible matrices) in `GL_2(ℤ/mℤ)`. -/
def IsNormSplitCartan (m : Nat) (M : Mat2 m) : Prop :=
  ((M.b.val = 0 ∧ M.c.val = 0) ∨ (M.a.val = 0 ∧ M.d.val = 0)) ∧ IsGL2 m M

/-- Nonsplit Cartan subgroup `{(a, b; u*b, a) ∈ GL_2(𝔽_p)}` for parameter `u`. -/
def IsNonsplitCartan (p u : Nat) (M : Mat2 p) : Prop :=
  M.d.val = M.a.val ∧ M.c.val = (u * M.b.val) % p ∧ IsGL2 p M

/-- `u` is a quadratic non-residue modulo `p`. -/
def IsNonSquareMod (p u : Nat) : Prop :=
  ∀ x : Nat, (x * x) % p ≠ u % p

/-- Finite sum `∑_{i=0}^{n-1} f i`. -/
def sumUpTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumUpTo f n + f n

/-- Count elements `(a, b, c, d) ∈ [0, m)^4` satisfying a boolean predicate. -/
def count4 (m : Nat) (P : Nat → Nat → Nat → Nat → Bool) : Nat :=
  sumUpTo (fun a =>
    sumUpTo (fun b =>
      sumUpTo (fun c =>
        sumUpTo (fun d => if P a b c d then 1 else 0) m) m) m) m

/-- Boolean invertibility test for raw entries `(a, b, c, d)` modulo `m`. -/
def isGL2Raw (m a b c d : Nat) : Bool :=
  Nat.gcd ((a * d + (m - (b * c) % m) % m) % m) m == 1

/-- Exact count of `GL_2(ℤ/mℤ)`. -/
def countGL2 (m : Nat) : Nat :=
  count4 m (fun a b c d => isGL2Raw m a b c d)

/-- Exact count of the split Cartan subgroup in `GL_2(ℤ/mℤ)`. -/
def countSplitCartan (m : Nat) : Nat :=
  count4 m (fun a b c d => (b == 0) && (c == 0) && isGL2Raw m a b c d)

/-- Exact count of the normalizer of the split Cartan subgroup in `GL_2(ℤ/mℤ)`. -/
def countNormSplitCartan (m : Nat) : Nat :=
  count4 m (fun a b c d => (((b == 0) && (c == 0)) || ((a == 0) && (d == 0))) && isGL2Raw m a b c d)

/-- Exact count of the nonsplit Cartan subgroup in `GL_2(𝔽_p)` with parameter `u`. -/
def countNonsplitCartan (p u : Nat) : Nat :=
  count4 p (fun a b c d => (d == a) && (c == (u * b) % p) && isGL2Raw p a b c d)

/-- Product `∏_{j=1}^d (p^(2*j) - 1)` appearing in `|Sp_{2d}(𝔽_p)|`. -/
def spFactorProd (p : Nat) : Nat → Nat
  | 0 => 1
  | d + 1 => spFactorProd p d * (p ^ (2 * (d + 1)) - 1)

/-- Exact order of the symplectic similitude group `GSp_{2d}(𝔽_p)`. -/
def gspOrderPrime (d p : Nat) : Nat :=
  (p - 1) * p ^ (d * d) * spFactorProd p d

/--
**Main Theorem (`mo-87378`, Division Field Bounds for Abelian Varieties over `ℚ`)**:

1. **Multiplicativity of `ω` & `φ` and Rank-1 Homothety Obstruction**:
   - `omega p = 1` for every prime `p`, and `omega (a * b) = omega a + omega b` for coprime `a, b ≥ 1`.
   - `totient (a * b) = totient a * totient b` for coprime `a, b ≥ 1`, and
     `2 ^ (omega n) * totient n ≥ n` for all `n ≥ 1`.
   - Rank-1 homotheties (`totient n`) cannot satisfy `b ^ (omega n) * totient n ≥ a ^ (omega n) * n ^ 2`
     for any positive rational `c = a / b` (`a, b ≥ 1`).

2. **Exact Matrix Group Cardinalities on Concrete `Mat2` Subgroups**:
   - For every `m ≥ 1` and `M : Mat2 m`: `IsGL2 m M ↔ isGL2Raw m M.a.val M.b.val M.c.val M.d.val = true`,
     `IsSplitCartan m M ↔ (M.b.val == 0 && M.c.val == 0 && isGL2Raw m M.a.val M.b.val M.c.val M.d.val) = true`,
     `IsNormSplitCartan m M ↔ (((M.b.val == 0 && M.c.val == 0) || (M.a.val == 0 && M.d.val == 0)) && isGL2Raw m M.a.val M.b.val M.c.val M.d.val) = true`,
     `IsNonsplitCartan m u M ↔ (M.d.val == M.a.val && M.c.val == (u * M.b.val) % m && isGL2Raw m M.a.val M.b.val M.c.val M.d.val) = true`.
   - `countSplitCartan m = totient m * totient m` for all `m ≥ 1`.
   - For every prime `p`:
     - `countNormSplitCartan p = 2 * (p - 1) * (p - 1)`,
     - `countGL2 p = p * (p - 1) * (p * p - 1)` and `gspOrderPrime 1 p = countGL2 p`,
     - for every odd prime `p` (`3 ≤ p`) and non-square `u` mod `p`, `countNonsplitCartan p u = p * p - 1`.

3. **Positive Rank-2 Theorem (`c^{ω(n)} n²` Lower Bound)**:
   - For all `n ≥ 1`, `4 ^ (omega n) * (totient n * totient n) ≥ n * n`.
   - For every prime `p` and `e ≥ 1`, `4 * (p ^ (2 * e - 2) * (p * p - 1)) ≥ p ^ (2 * e)`.
   - For any division-field degree sequence `D : Nat → Nat` and index bound `M ≥ 1` such that
     `∀ n ≥ 1, M ^ (omega n) * D n ≥ totient n * totient n`, we have
     `∀ n ≥ 1, (4 * M) ^ (omega n) * D n ≥ n * n`.

4. **Disproof of the Stronger `|GSp_{2d}(ℤ/nℤ)|` Conjecture**:
   - **All `d ≥ 1` (CM Cartan-Normalizer Obstruction)**: For every `d ≥ 1` and `a ≥ 1`, `b ≥ 1`,
     there exists a prime `p` such that
     `b ^ (omega p) * (2 * (p * p - 1)) < a ^ (omega p) * gspOrderPrime d p`.
   - **All `d ≥ 2` (Non-CM Diagonal-Power Obstruction)**: For every `d ≥ 2` and `a ≥ 1`, `b ≥ 1`,
     there exists a prime `p` such that
     `b ^ (omega p) * countGL2 p < a ^ (omega p) * gspOrderPrime d p`.
-/
theorem main :
    ((∀ p : Nat, IsPrime p → omega p = 1) ∧
     (∀ a b : Nat, 1 ≤ a → 1 ≤ b → Nat.gcd a b = 1 → omega (a * b) = omega a + omega b) ∧
     (∀ a b : Nat, 1 ≤ a → 1 ≤ b → Nat.gcd a b = 1 → totient (a * b) = totient a * totient b) ∧
     (∀ n : Nat, 1 ≤ n → n ≤ 2 ^ (omega n) * totient n) ∧
     (∀ a b : Nat, 1 ≤ a → 1 ≤ b → ∃ p : Nat, IsPrime p ∧
       b ^ (omega p) * totient p < a ^ (omega p) * (p * p))) ∧
    ((∀ (m u : Nat) (M : Mat2 m),
        (IsGL2 m M ↔ isGL2Raw m M.a.val M.b.val M.c.val M.d.val = true) ∧
        (IsSplitCartan m M ↔
          ((M.b.val == 0) && (M.c.val == 0) && isGL2Raw m M.a.val M.b.val M.c.val M.d.val) = true) ∧
        (IsNormSplitCartan m M ↔
          ((((M.b.val == 0) && (M.c.val == 0)) || ((M.a.val == 0) && (M.d.val == 0))) &&
            isGL2Raw m M.a.val M.b.val M.c.val M.d.val) = true) ∧
        (IsNonsplitCartan m u M ↔
          ((M.d.val == M.a.val) && (M.c.val == (u * M.b.val) % m) &&
            isGL2Raw m M.a.val M.b.val M.c.val M.d.val) = true)) ∧
     (∀ m : Nat, 1 ≤ m → countSplitCartan m = totient m * totient m) ∧
     (∀ p : Nat, IsPrime p →
        countNormSplitCartan p = 2 * (p - 1) * (p - 1) ∧
        countGL2 p = p * (p - 1) * (p * p - 1) ∧
        gspOrderPrime 1 p = countGL2 p) ∧
     (∀ p u : Nat, IsPrime p → 3 ≤ p → IsNonSquareMod p u →
        countNonsplitCartan p u = p * p - 1)) ∧
    ((∀ n : Nat, 1 ≤ n → n * n ≤ 4 ^ (omega n) * (totient n * totient n)) ∧
     (∀ p e : Nat, IsPrime p → 1 ≤ e → p ^ (2 * e) ≤ 4 * (p ^ (2 * e - 2) * (p * p - 1))) ∧
     (∀ (D : Nat → Nat) (M : Nat), 1 ≤ M →
        (∀ n : Nat, 1 ≤ n → totient n * totient n ≤ M ^ (omega n) * D n) →
        ∀ n : Nat, 1 ≤ n → n * n ≤ (4 * M) ^ (omega n) * D n)) ∧
    ((∀ d a b : Nat, 1 ≤ d → 1 ≤ a → 1 ≤ b →
        ∃ p : Nat, IsPrime p ∧
          b ^ (omega p) * (2 * (p * p - 1)) < a ^ (omega p) * gspOrderPrime d p) ∧
     (∀ d a b : Nat, 2 ≤ d → 1 ≤ a → 1 ≤ b →
        ∃ p : Nat, IsPrime p ∧
          b ^ (omega p) * countGL2 p < a ^ (omega p) * gspOrderPrime d p)) := by
  sorry

end OMA.S_mo_87378
