import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

namespace OMA.S_mo_322761

/-- The Kronecker symbol `(D / p)` at a prime `p`: for `p = 2` it is the
quadratic character modulo `8`, and for odd primes it coincides with the
Legendre/Jacobi symbol `jacobiSym D p`. -/
def kroneckerPrime (D : ℤ) (p : ℕ) : ℤ :=
  if p = 2 then
    if D % 2 = 0 then 0 else if D % 8 = 1 ∨ D % 8 = 7 then 1 else -1
  else
    jacobiSym D p

/-- The Dedekind psi function `Ψ(t) = t ∏_{p ∣ t} (1 + 1 / p)`. -/
def dedekindPsi (t : ℕ) : ℚ :=
  (t : ℚ) * ∏ p ∈ t.primeFactors, (1 + ((p : ℚ))⁻¹)

/-- The index-raising operator `V_N : J_{k,1} → J_{k,N}` acting on Fourier
coefficients `c(D)` of a Jacobi form of weight `k` and index `1`. -/
def VN (k N : ℕ) (c : ℤ → ℚ) (D r : ℤ) : ℚ :=
  if (4 * (N : ℤ)) ∣ (r ^ 2 - D) then
    ∑ d ∈ (Int.gcd r N).divisors,
      if (4 * (N : ℤ) * (d : ℤ)) ∣ (r ^ 2 - D) then
        ((d : ℚ) ^ (k - 1)) * c (D / ((d : ℤ) ^ 2))
      else 0
  else 0

/-- The Petersson adjoint `V_N^* : J_{k,N} → J_{k,1}` acting on Fourier
coefficients `g(D, r)` of a Jacobi form of weight `k` and index `N`. -/
def VNStar (k N : ℕ) (g : ℤ → ℤ → ℚ) (D : ℤ) : ℚ :=
  if D % 4 = 0 ∨ D % 4 = 1 then
    ∑ d ∈ N.divisors,
      ((d : ℚ) ^ (k - 2)) *
        ∑ s ∈ Finset.range (2 * d),
          if (4 * (d : ℤ)) ∣ ((s : ℤ) ^ 2 - D) then
            g (((N / d : ℕ) : ℤ) ^ 2 * D) (((N / d : ℕ) : ℤ) * (s : ℤ))
          else 0
  else 0

/-- The prime Hecke operator `T(p)` acting on Fourier coefficients of Jacobi
forms of weight `k` and index `1` (Eichler-Zagier / Kohnen formula). -/
def heckePrime (k p : ℕ) (c : ℤ → ℚ) (D : ℤ) : ℚ :=
  if D % 4 = 0 ∨ D % 4 = 1 then
    c ((p : ℤ) ^ 2 * D) +
      ((p : ℚ) ^ (k - 2)) * (kroneckerPrime D p : ℚ) * c D +
      if ((p : ℤ) ^ 2) ∣ D ∧
          ((D / (p : ℤ) ^ 2) % 4 = 0 ∨ (D / (p : ℤ) ^ 2) % 4 = 1) then
        ((p : ℚ) ^ (2 * k - 3)) * c (D / (p : ℤ) ^ 2)
      else 0
  else 0

/-- The prime-power Hecke operator `T(p^a)` on `J_{k,1}` Fourier coefficients,
defined by the standard Hecke recurrence
`T(p^{a+2}) = T(p) T(p^{a+1}) - p^{2k-3} T(p^a)`. -/
def heckePrimePow (k p : ℕ) : ℕ → (ℤ → ℚ) → (ℤ → ℚ)
  | 0, c, D => if D % 4 = 0 ∨ D % 4 = 1 then c D else 0
  | 1, c, D => heckePrime k p c D
  | a + 2, c, D =>
      heckePrime k p (heckePrimePow k p (a + 1) c) D -
        ((p : ℚ) ^ (2 * k - 3)) * heckePrimePow k p a c D

/-- The general Hecke operator `T(n)` on `J_{k,1}` Fourier coefficients,
obtained by composing `T(p^{v_p(n)})` over the prime factors `p` of `n`. -/
def heckeOp (k n : ℕ) (c : ℤ → ℚ) : ℤ → ℚ :=
  (n.primeFactors.sort (· ≤ ·)).foldl
    (fun acc p => heckePrimePow k p (n.factorization p) acc)
    (fun D => if D % 4 = 0 ∨ D % 4 = 1 then c D else 0)

/-- Kohnen-Skoruppa (1989, Proposition (ii)): on Fourier coefficients of Jacobi
forms of weight `k ≥ 2` and index `1`, the composite `V_N^* V_N` decomposes as
`∑_{t ∣ N} Ψ(t) t^{k-2} T(N / t)`, together with the Hecke algebra relations,
multiplicativity of `V_N^* V_N`, and the explicit prime specialization. -/
theorem main :
    ∀ (k : ℕ), 2 ≤ k →
      ∀ (c : ℤ → ℚ),
        (∀ (N : ℕ), 1 ≤ N → ∀ (D : ℤ),
          VNStar k N (VN k N c) D =
            ∑ t ∈ N.divisors,
              dedekindPsi t * ((t : ℚ) ^ (k - 2)) * heckeOp k (N / t) c D) ∧
        (∀ (m n : ℕ), 1 ≤ m → 1 ≤ n → Nat.Coprime m n → ∀ (D : ℤ),
          heckeOp k (m * n) c D = heckeOp k m (heckeOp k n c) D) ∧
        (∀ (p a : ℕ), Nat.Prime p → 1 ≤ a → ∀ (D : ℤ),
          heckeOp k (p ^ (a + 1)) c D =
            heckePrime k p (heckeOp k (p ^ a) c) D -
              ((p : ℚ) ^ (2 * k - 3)) * heckeOp k (p ^ (a - 1)) c D) ∧
        (∀ (M N : ℕ), 1 ≤ M → 1 ≤ N → Nat.Coprime M N → ∀ (D : ℤ),
          VNStar k (M * N) (VN k (M * N) c) D =
            VNStar k M (VN k M (VNStar k N (VN k N c))) D) ∧
        (∀ (p : ℕ), Nat.Prime p → ∀ (D : ℤ),
          VNStar k p (VN k p c) D =
            heckePrime k p c D +
              ((p : ℚ) + 1) * ((p : ℚ) ^ (k - 2)) *
                (if D % 4 = 0 ∨ D % 4 = 1 then c D else 0)) := by
  sorry

end OMA.S_mo_322761
