import Mathlib.Init

/-!
MO 164682 asks about the logical step at the start of p. 7 of Ribet's
"On the equation a^p + 2^α b^p + c^p = 0". We use exactly the conductor
information in the preceding sentence (t in {0,1,3,5} and t ≤ 3 iff
4 divides B). Write the positive exponents as p+1 and α+1.
For any normalized solution (a and c odd), t = 5 is equivalent to the permitted
case of Theorem 3. In all forbidden cases EVERY possible lowered level
dividing 2^t has genus zero. Thus the contradiction in the level-lowering
step is absence of a weight-two cusp form, not an inertia calculation
at level 32. This explains the deduction, not the modularity or
level-lowering theorems themselves.
-/

namespace OMA.S_mo_164682

/-- Euler totient of `2^m`: `φ(1) = 1`, `φ(2^{m+1}) = 2^m`. -/
def phiPow2 : Nat → Nat
  | 0 => 1
  | m + 1 => 2 ^ m

/-- Index `μ(2^t) = [SL_2(ℤ) : Γ_0(2^t)] = 3 · 2^{t-1}` for `t ≥ 1` (and `1` for `t = 0`). -/
def indexGamma0Pow2 : Nat → Nat
  | 0 => 1
  | t + 1 => 3 * 2 ^ t

/-- Number of elliptic points of order `2` on `X_0(2^t)`: `1` for `t ≤ 1`, `0` for `t ≥ 2`. -/
def nu2Pow2 : Nat → Nat
  | 0 => 1
  | 1 => 1
  | _ + 2 => 0

/-- Number of elliptic points of order `3` on `X_0(2^t)`: `1` for `t = 0`, `0` for `t ≥ 1`. -/
def nu3Pow2 : Nat → Nat
  | 0 => 1
  | _ + 1 => 0

/-- Sum of `f k` for `k = 0, 1, ..., m`. -/
def natSumRange (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | m + 1 => natSumRange f m + f (m + 1)

/-- Number of cusps `ν_∞(2^t) = ∑_{k=0}^t φ(gcd(2^k, 2^{t-k})) = ∑_{k=0}^t φ(2^{min(k, t-k)})`. -/
def nuInfPow2 (t : Nat) : Nat :=
  natSumRange (fun k => phiPow2 (Nat.min k (t - k))) t

/-- Twelve times the genus of `X_0(2^t)` from the Riemann–Hurwitz formula:
    `12 g = 12 + μ - 3 ν_2 - 4 ν_3 - 6 ν_∞`. -/
def genus12X0Pow2 (t : Nat) : Int :=
  12 + (indexGamma0Pow2 t : Int) - 3 * (nu2Pow2 t : Int) - 4 * (nu3Pow2 t : Int) - 6 * (nuInfPow2 t : Int)

/-- Genus `g(X_0(2^t)) = (12 g) / 12`. -/
def genusX0Pow2 (t : Nat) : Int :=
  genus12X0Pow2 t / 12


theorem main : ∀ (p α t : Nat) (a b c : Int),
    ¬ (2 ∣ a ∧ 2 ∣ c) →
    a^(p+1) + 2^(α+1)*b^(p+1) + c^(p+1) = 0 →
    (t = 0 ∨ t = 1 ∨ t = 3 ∨ t = 5) →
    (t ≤ 3 ↔ (4 : Int) ∣ 2^(α+1)*b^(p+1)) →
    (t = 5 ↔ α = 0 ∧ ¬ 2 ∣ a*b*c) ∧
    ((∃ u : Nat, u ≤ t ∧ 0 < genusX0Pow2 u) ↔ α = 0 ∧ ¬ 2 ∣ a*b*c) := by
  sorry

end OMA.S_mo_164682
