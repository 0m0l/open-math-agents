import Mathlib.Logic.Basic

/-!
# Problem mo-474803: Compute weight of modular form from its Fourier coefficients

Given a normalized Hecke eigenform `f(q) = ∑_{n ≥ 1} a_n q^n ∈ S_k(Γ₀(N), χ)`
with unknown weight `k` and unknown level `N`, we formalize from first principles
the exact deterministic Hecke-operator weight-recovery algorithm and verify it
on genuine modular eta-product `q`-expansions:

1. **First-principles Hecke operator `T_p` on `q`-expansions**:
   For `p ≥ 2`, weight `k ≥ 1`, and nebentypus value `χ_p ∈ {-1, 0, 1}`
   (`χ_p = 0` at bad primes `p ∣ N`, `χ_p = ±1` at good primes `p ∤ N`),
   `(T_p f)(n) = f(p * n) + χ_p * p^(k - 1) * (if p ∣ n then f(n / p) else 0)`.
   From the eigenform equation `∀ n, T_p f n = f(p) * f(n)` with `f(1) = 1`, we
   derive:
   - Exact prime-square identity `f(p)² - f(p²) = χ_p * p^(k - 1)`.
   - All-`p`-power recurrence `f(p^(m+2)) = f(p) * f(p^(m+1)) - χ_p * p^(k-1) * f(p^m)`.
   - General Cassini-Hankel determinant identity for all `m : Nat`:
     `f(p^(m+1))² - f(p^m) * f(p^(m+2)) = (χ_p * p^(k - 1))^(m + 1)`.
   - Good vs. bad prime detection: if `χ_p = 0` then `f(p)² - f(p²) = 0` and
     `f(p^m) = f(p)^m` for all `m`; if `χ_p ∈ {-1, 1}` then `f(p)² - f(p²) ≠ 0`.
2. **Deterministic Weight Recovery & Uniqueness Theorem**:
   Define `padicLog p n` (exact `p`-adic valuation of `n : Nat`) and
   `recoverWeight p a_p a_{p²} := 1 + padicLog p (Int.natAbs (a_p * a_p - a_{p²}))`.
   For every `p ≥ 2`, `k ≥ 1`, and `χ_p ∈ {-1, 1}`:
   - `recoverWeight p (f p) (f (p * p)) = k` (recovers `k` without knowing `N` or `χ_p`!).
   - If two normalized Hecke eigenforms `f` (weight `k₁`) and `g` (weight `k₂`)
     share a good prime `p ≥ 2` with `f(p) = g(p)` and `f(p²) = g(p²)`, then
     `k₁ = k₂` and `χ₁ = χ₂`.
3. **First-principles verification on genuine modular eigenforms**:
   Computing exact truncated `q`-expansions modulo `q¹⁰` directly from the
   Dedekind eta-product definitions:
   - Ramanujan's `Δ(q) = q ∏ (1 - q^m)²⁴ ∈ S₁₂(SL₂(ℤ))`: `recoverWeight` at
     `p = 2` and `p = 3` both return `12`.
   - Elliptic curve newform `f₁₁(q) = q ∏ (1 - q^m)² (1 - q^(11m))² ∈ S₂(Γ₀(11))`:
     `recoverWeight` at `p = 2` and `p = 3` both return `2`.
   - Weight-4 newform `f₅(q) = q ∏ (1 - q^m)⁴ (1 - q^(5m))⁴ ∈ S₄(Γ₀(5))`:
     `recoverWeight` at `p = 2` and `p = 3` both return `4`.
-/

namespace OMA.S_mo_474803

/-- Hecke operator `(T_p f)(n)` acting on a `q`-expansion `f : Nat → Int` at
prime/base `p`, weight `k`, and nebentypus value `chi_p`. -/
def heckeOp (p k : Nat) (chi_p : Int) (f : Nat → Int) (n : Nat) : Int :=
  f (p * n) + chi_p * ((p ^ (k - 1) : Nat) : Int) * (if p ∣ n then f (n / p) else 0)

/-- Exact `p`-adic valuation of `n : Nat` (fuel-bounded by `n`). -/
def padicLogAux (p : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n =>
    if 2 ≤ p ∧ 0 < n ∧ n % p = 0 then 1 + padicLogAux p fuel (n / p) else 0

/-- Exact `p`-adic valuation `v_p(n)` of a positive natural number `n`. -/
def padicLog (p n : Nat) : Nat := padicLogAux p n n

/-- Deterministic weight-recovery algorithm from `(p, a_p, a_{p²})`:
returns `1 + v_p(|a_p² - a_{p²}|)`. -/
def recoverWeight (p : Nat) (ap ap2 : Int) : Nat :=
  1 + padicLog p (Int.natAbs (ap * ap - ap2))

/-- Lookup the `i`-th coefficient of a truncated `q`-series `List Int`. -/
def coeffAt : List Int → Nat → Int
  | [], _ => 0
  | c :: _, 0 => c
  | _ :: cs, i + 1 => coeffAt cs i

/-- Multiply a truncated `q`-series (of length `N`) by `(1 - q^m)` modulo `q^N`. -/
def mulOneMinusPow (m : Nat) (cs : List Int) : List Int :=
  (List.range cs.length).map (fun i =>
    coeffAt cs i - (if m ≤ i then coeffAt cs (i - m) else 0))

/-- Truncated Cauchy product of two `q`-series modulo `q^N`. -/
def seriesMulTrunc (N : Nat) (a b : List Int) : List Int :=
  (List.range N).map (fun i =>
    (List.range (i + 1)).foldl (fun acc j => acc + coeffAt a j * coeffAt b (i - j)) 0)

/-- Truncated `q`-expansion of `∏_{j=1}^{bound} (1 - q^j)` modulo `q^N`. -/
def eulerProdTrunc (N : Nat) : Nat → List Int
  | 0 => 1 :: List.replicate (N - 1) 0
  | j + 1 => mulOneMinusPow (j + 1) (eulerProdTrunc N j)

/-- Truncated `q`-expansion of `Δ(q) = q ∏ (1 - q^m)²⁴` modulo `q¹⁰`. -/
def deltaTrunc : List Int :=
  let e1 := eulerProdTrunc 9 8
  let e2 := seriesMulTrunc 9 e1 e1
  let e4 := seriesMulTrunc 9 e2 e2
  let e8 := seriesMulTrunc 9 e4 e4
  let e16 := seriesMulTrunc 9 e8 e8
  0 :: seriesMulTrunc 9 e16 e8

/-- Truncated `q`-expansion of `f₁₁(q) = q ∏ (1 - q^m)² (1 - q^(11m))²` modulo `q¹⁰`. -/
def f11Trunc : List Int :=
  let e1 := eulerProdTrunc 9 8
  0 :: seriesMulTrunc 9 e1 e1

/-- Truncated `q`-expansion of `f₅(q) = q ∏ (1 - q^m)⁴ (1 - q^(5m))⁴` modulo `q¹⁰`. -/
def f5Trunc : List Int :=
  let e1 := eulerProdTrunc 9 8
  let e2 := seriesMulTrunc 9 e1 e1
  let e4 := seriesMulTrunc 9 e2 e2
  let s1 := mulOneMinusPow 5 (1 :: List.replicate 8 0)
  let s2 := seriesMulTrunc 9 s1 s1
  let s4 := seriesMulTrunc 9 s2 s2
  0 :: seriesMulTrunc 9 e4 s4

theorem main :
    -- (1) First-principles Hecke operator laws: prime-square identity,
    --     all-`p`-power recurrence, Cassini-Hankel determinant, and bad-prime behavior.
    (∀ (p k : Nat) (chi_p : Int) (f : Nat → Int),
      2 ≤ p →
      f 1 = 1 →
      (∀ n : Nat, heckeOp p k chi_p f n = f p * f n) →
      (f p * f p - f (p * p) = chi_p * ((p ^ (k - 1) : Nat) : Int)) ∧
      (∀ m : Nat,
        f (p ^ (m + 2)) = f p * f (p ^ (m + 1)) - chi_p * ((p ^ (k - 1) : Nat) : Int) * f (p ^ m)) ∧
      (∀ m : Nat,
        f (p ^ (m + 1)) * f (p ^ (m + 1)) - f (p ^ m) * f (p ^ (m + 2)) =
          (chi_p * ((p ^ (k - 1) : Nat) : Int)) ^ (m + 1)) ∧
      (chi_p = 0 → f p * f p - f (p * p) = 0 ∧ ∀ m : Nat, f (p ^ m) = (f p) ^ m)) ∧
    -- (2) Deterministic weight recovery and eigenform weight uniqueness at any good prime.
    ((∀ (p k : Nat) (chi_p : Int) (f : Nat → Int),
        2 ≤ p → 1 ≤ k → (chi_p = 1 ∨ chi_p = -1) →
        f 1 = 1 →
        (∀ n : Nat, heckeOp p k chi_p f n = f p * f n) →
        f p * f p - f (p * p) ≠ 0 ∧ recoverWeight p (f p) (f (p * p)) = k) ∧
      (∀ (p k₁ k₂ : Nat) (chi₁ chi₂ : Int) (f g : Nat → Int),
        2 ≤ p → 1 ≤ k₁ → 1 ≤ k₂ →
        (chi₁ = 1 ∨ chi₁ = -1) → (chi₂ = 1 ∨ chi₂ = -1) →
        f 1 = 1 → g 1 = 1 →
        (∀ n : Nat, heckeOp p k₁ chi₁ f n = f p * f n) →
        (∀ n : Nat, heckeOp p k₂ chi₂ g n = g p * g n) →
        f p = g p → f (p * p) = g (p * p) →
        k₁ = k₂ ∧ chi₁ = chi₂)) ∧
    -- (3) First-principles verification on genuine modular eigenforms `Δ`, `f₁₁`, `f₅`.
    ((coeffAt deltaTrunc 1 = 1 ∧ coeffAt deltaTrunc 2 = -24 ∧ coeffAt deltaTrunc 4 = -1472 ∧
        coeffAt deltaTrunc 3 = 252 ∧ coeffAt deltaTrunc 9 = -113643 ∧
        recoverWeight 2 (coeffAt deltaTrunc 2) (coeffAt deltaTrunc 4) = 12 ∧
        recoverWeight 3 (coeffAt deltaTrunc 3) (coeffAt deltaTrunc 9) = 12) ∧
      (coeffAt f11Trunc 1 = 1 ∧ coeffAt f11Trunc 2 = -2 ∧ coeffAt f11Trunc 4 = 2 ∧
        coeffAt f11Trunc 3 = -1 ∧ coeffAt f11Trunc 9 = -2 ∧
        recoverWeight 2 (coeffAt f11Trunc 2) (coeffAt f11Trunc 4) = 2 ∧
        recoverWeight 3 (coeffAt f11Trunc 3) (coeffAt f11Trunc 9) = 2) ∧
      (coeffAt f5Trunc 1 = 1 ∧ coeffAt f5Trunc 2 = -4 ∧ coeffAt f5Trunc 4 = 8 ∧
        coeffAt f5Trunc 3 = 2 ∧ coeffAt f5Trunc 9 = -23 ∧
        recoverWeight 2 (coeffAt f5Trunc 2) (coeffAt f5Trunc 4) = 4 ∧
        recoverWeight 3 (coeffAt f5Trunc 3) (coeffAt f5Trunc 9) = 4)) := by
  sorry

end OMA.S_mo_474803
