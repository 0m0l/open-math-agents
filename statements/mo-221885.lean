import Mathlib.Logic.Basic

namespace OMA.S_mo_221885

/-!
# Unnormalized Kauffman Homology of the Unknot: B_n vs. D_n (MO 221885)

We formalize the triply graded Poincare series of unnormalized HOMFLY and
Kauffman homology of the unknot together with the exact structural difference
between the `D_N = SO(2N)` and `B_N = SO(2N + 1)` specializations:

1. **Unnormalized HOMFLY Poincare series**:
   `P_HOMFLY(a, q, t) = (1 + a * t) / (1 - q)` satisfies
   `(1 - q) * P_HOMFLY(a, q, t) = 1 + a * t`, and its Euler characteristic
   specialization `t = -1, a = q^N` equals `[N]_q = 1 + q + ... + q^(N - 1)`.
2. **Unnormalized Kauffman Poincare series (Gukov-Walcher)**:
   `P_Kauffman(a, q, t) = 1 + (1 + a * t) / (1 - q)` satisfies
   `(1 - q) * P_Kauffman(a, q, t) = 2 - q + a * t`.
3. **Symmetric `SO(M)` specialization `F_M(q) = 1 + (q^(M-1) - q^(-(M-1))) / (q - q^(-1))`**:
   For every `M >= 2`, `F_M(q)` satisfies the exact Laurent identity
   `(q - q^(-1)) * F_M(q) = (q - q^(-1)) + (q^(M-1) - q^(-(M-1)))`,
   Poincare duality `F_M(q^(-1)) = F_M(q)`, and total dimension `F_M(1) = M`.
4. **Exact difference between `D_N = SO(2N)` and `B_N = SO(2N + 1)` (`N >= 1`)**:
   - **Degree-0 multiplicity**: `coeff_{q^0}(F_{2N}) = 2` (`D_N`), whereas
     `coeff_{q^0}(F_{2N+1}) = 1` (`B_N`).
   - **Degree parity**: `F_{2N}` is supported exclusively in even `q`-degrees
     (every odd degree vanishes), whereas `F_{2N+1}` has `d = 0` as its unique
     even degree and all other nonzero terms lie in odd `q`-degrees.
   - **Total dimension**: `F_{2N}(1) = 2N` vs. `F_{2N+1}(1) = 2N + 1`.
-/

/-- Finite sum `f 0 + f 1 + ... + f (n - 1)` in `Int`. -/
def natSumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => natSumInt n f + f n

/-- Coefficient of `a^i q^j t^k` in the unnormalized HOMFLY Poincare series
    `(1 + a * t) / (1 - q)`. -/
def homflyUnknotCoeff (i _j k : Nat) : Int :=
  if (i = 0 ∧ k = 0) ∨ (i = 1 ∧ k = 1) then 1 else 0

/-- Coefficient of `a^i q^j t^k` in the unnormalized Kauffman Poincare series
    `1 + (1 + a * t) / (1 - q)`. -/
def kauffmanUnknotCoeff (i j k : Nat) : Int :=
  (if i = 0 ∧ j = 0 ∧ k = 0 then 1 else 0) + homflyUnknotCoeff i j k

/-- Coefficient of `a^i q^j t^k` in `(1 - q) * P(a, q, t)`. -/
def mulOneMinusQ (P : Nat → Nat → Nat → Int) (i j k : Nat) : Int :=
  match j with
  | 0 => P i 0 k
  | j' + 1 => P i (j' + 1) k - P i j' k

/-- Coefficient of `q^j` in the `sl_N` Euler-characteristic specialization
    `P_HOMFLY(q^N, q, -1)`. -/
def homflyEulerSpec (N j : Nat) : Int :=
  homflyUnknotCoeff 0 j 0 - (if j ≥ N then homflyUnknotCoeff 1 (j - N) 1 else 0)

/-- Coefficient of `q^d` in the unnormalized `SO(M)` Kauffman Laurent
    polynomial `F_M(q) = 1 + sum_{k=0}^{M-2} q^(2k - (M - 2))` (for `M >= 2`). -/
def kauffmanSOCoeff (M : Nat) (d : Int) : Int :=
  (if d = 0 then 1 else 0) +
    natSumInt (M - 1) (fun k => if (2 * k : Int) - ((M - 2 : Nat) : Int) = d then 1 else 0)

/-- Coefficient of `q^d` in `(q - q^(-1)) * F(q)` for a Laurent series `F`. -/
def mulQMinusQInv (F : Int → Int) (d : Int) : Int :=
  F (d - 1) - F (d + 1)

/-- Total dimension `F_M(1)` obtained by summing `kauffmanSOCoeff M d` over
    `d in [-(M - 2), M - 2]`. -/
def kauffmanSOTotalDim (M : Nat) : Int :=
  natSumInt (2 * M - 3) (fun j => kauffmanSOCoeff M ((j : Int) - ((M - 2 : Nat) : Int)))

/-- Main theorem for MO 221885:
    (1) `(1 - q) * P_HOMFLY = 1 + a * t` and `P_HOMFLY(q^N, q, -1) = [N]_q`.
    (2) `(1 - q) * P_Kauffman = 2 - q + a * t`.
    (3) For every `M >= 2`, `F_M(q)` satisfies the Kauffman Laurent identity,
        palindromic symmetry `F_M(q^(-1)) = F_M(q)`, and `F_M(1) = M`.
    (4) For every `N >= 1`, `D_N = SO(2N)` has `q^0`-coefficient `2` and
        purely even support, whereas `B_N = SO(2N + 1)` has `q^0`-coefficient
        `1` and all other nonzero terms in odd degrees. -/
theorem main :
    (∀ i j k : Nat,
        mulOneMinusQ homflyUnknotCoeff i j k =
          (if i = 0 ∧ j = 0 ∧ k = 0 then 1 else 0) +
          (if i = 1 ∧ j = 0 ∧ k = 1 then 1 else 0)) ∧
    (∀ N j : Nat,
        homflyEulerSpec N j = if j < N then 1 else 0) ∧
    (∀ i j k : Nat,
        mulOneMinusQ kauffmanUnknotCoeff i j k =
          (if i = 0 ∧ j = 0 ∧ k = 0 then 2 else 0) -
          (if i = 0 ∧ j = 1 ∧ k = 0 then 1 else 0) +
          (if i = 1 ∧ j = 0 ∧ k = 1 then 1 else 0)) ∧
    (∀ M : Nat, M ≥ 2 → ∀ d : Int,
        mulQMinusQInv (kauffmanSOCoeff M) d =
          (if d = 1 then 1 else 0) - (if d = -1 then 1 else 0) +
          (if d = ((M - 1 : Nat) : Int) then 1 else 0) -
          (if d = -((M - 1 : Nat) : Int) then 1 else 0)) ∧
    (∀ M : Nat, M ≥ 2 → ∀ d : Int,
        kauffmanSOCoeff M (-d) = kauffmanSOCoeff M d) ∧
    (∀ M : Nat, M ≥ 2 → kauffmanSOTotalDim M = (M : Int)) ∧
    (∀ N : Nat, N ≥ 1 →
        kauffmanSOCoeff (2 * N) 0 = 2 ∧
        (∀ d : Int, d % 2 ≠ 0 → kauffmanSOCoeff (2 * N) d = 0)) ∧
    (∀ N : Nat, N ≥ 1 →
        kauffmanSOCoeff (2 * N + 1) 0 = 1 ∧
        (∀ d : Int, d ≠ 0 → d % 2 = 0 → kauffmanSOCoeff (2 * N + 1) d = 0)) := by
  sorry

end OMA.S_mo_221885
