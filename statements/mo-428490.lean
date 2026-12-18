import Mathlib

/-!
# A Chebyshev-polynomial primality test for Mersenne and Wagstaff numbers

Source: https://mathoverflow.net/questions/428490
Credit: Sudharsan Rajendiran

The asker (inspired by K. S. Chu, Chebyshev polynomials and higher order Lucas Lehmer
algorithm) observed the following test and asks for a proof or a counterexample.
Let `N = (-a^p - 1)/(-a - 1)`, with `a = 2` (Wagstaff numbers `(2^p + 1)/3`) or `a = -2`
(Mersenne numbers `2^p - 1`). Let `S_0 = 7` and `S_i = 2 T_{|a|}(S_{i-1}/2)`, where `T_n` is the
Chebyshev polynomial of the first kind. Then `N` is prime if
`S_{p-1} ≡ 2 T_k(3/2) (mod N)` with `k = |a| - (-|a|/a) - (-1)^((p - |a|/a)/2)`.
In an edit the asker adds the same test for `a = 3` or `a = -3`, with `S_0 = 52`, the
congruence `S_{p-1} ≡ 2 T_k(4/2) (mod N)` and `k = |a| - (-|a|/a) - (-1)^((N - |a|/a)/2)`.
We state all four cases, in the direction the asker states (the test implies primality).

Conventions:
* `V k x = 2 T_k(x/2)`, i.e. `V 0 x = 2`, `V 1 x = x`, `V (k+2) x = x V (k+1) x - V k x`;
  thus `2 T_{|a|}(S/2) = V |a| S`, `2 T_k(3/2) = V k 3` and `2 T_k(4/2) = V k 4`.
* The asker does not say which `p` are allowed; we take `p` an odd prime (the setting of
  Mersenne and Wagstaff numbers). All divisions in the formulas are exact.
-/

namespace OMA.S_mo_428490

/-- `V k x = 2 T_k(x/2)` for the Chebyshev polynomial `T_k` of the first kind. -/
def V : ℕ → ℤ → ℤ
  | 0, _ => 2
  | 1, x => x
  | (k + 2), x => x * V (k + 1) x - V k x

/-- `N = (-a^p - 1)/(-a - 1)`. -/
def N (a : ℤ) (p : ℕ) : ℤ := (-(a ^ p) - 1) / (-a - 1)

/-- `S_0 = s0` and `S_i = 2 T_{|a|}(S_{i-1}/2)`. -/
def S (a s0 : ℤ) : ℕ → ℤ
  | 0 => s0
  | (i + 1) => V a.natAbs (S a s0 i)

/-- The index `k = |a| - (-|a|/a) - (-1)^((m - |a|/a)/2)`, where `m` is `p` (for `a = ±2`)
or `N` (for `a = ±3`). -/
def idx (a m : ℤ) : ℕ :=
  (|a| - (-|a| / a) - (-1) ^ ((m - |a| / a) / 2).toNat).toNat

/-- The test: `S_{p-1} ≡ 2 T_k(c/2) (mod N)`. -/
def test (a s0 c m : ℤ) (p : ℕ) : Prop :=
  S a s0 (p - 1) ≡ V (idx a m) c [ZMOD N a p]

theorem main :
    ∀ p : ℕ, p.Prime → 3 ≤ p →
      (test 2 7 3 (p : ℤ) p → (N 2 p).natAbs.Prime) ∧
      (test (-2) 7 3 (p : ℤ) p → (N (-2) p).natAbs.Prime) ∧
      (test 3 52 4 (N 3 p) p → (N 3 p).natAbs.Prime) ∧
      (test (-3) 52 4 (N (-3) p) p → (N (-3) p).natAbs.Prime) := by
  sorry

end OMA.S_mo_428490
