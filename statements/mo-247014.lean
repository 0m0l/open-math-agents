import Mathlib.Init

/-!
# Artin invariant of an elliptic supersingular K3 surface via the Shioda-Tate formula

Source: https://mathoverflow.net/questions/247014

Let `X` be a supersingular K3 surface over an algebraically closed field `k` of prime
characteristic `p`, so `rank(NS(X)) = 22` and `|disc(NS(X))| = p^(2 * sigma)` with
`1 <= sigma <= 10` (Artin's theorem).

When `X -> P^1` carries a Jacobian elliptic fibration (with section), the question asks
how to compute the Artin invariant `sigma` (extending the quasi-elliptic case where
`rank(MW(X)) = 0`).

By the Shioda-Tate rank and discriminant formulas:
1. `rank(MW(X)) + 2 + sum_v (m_v - 1) = 22`, so `rank(MW(X)) = 20 - sum_v (m_v - 1)`.
2. Combining the finite-index discriminant identity `det(T) = |MW_tors|^2 * det(T^sat)`
   with the orthogonal height-pairing decomposition `det(NS(X)) = det(T^sat) * reg(MW(X))`
   yields the Shioda-Tate discriminant identity:
   `|MW_tors|^2 * p^(2 * sigma) * regDen = det(T) * regNum`,
   where `reg(MW(X)) = regNum / regDen` is the Mordell-Weil regulator.
3. Taking `p`-adic valuations `v_p` for prime `p >= 2` yields the exact Artin invariant
   formula for any elliptic supersingular K3 surface:
   `2 * sigma + 2 * v_p(|MW_tors|) + v_p(regDen) = v_p(det(T)) + v_p(regNum)`,
   which uniquely determines `sigma` and specializes for `rank(MW) = 0` (`reg = 1`)
   to the quasi-elliptic formula `2 * sigma + 2 * v_p(|MW_tors|) = v_p(det(T))`.
4. Concrete verifications: an extremal `p = 2` surface (`D_16 + D_4`, `det(T) = 16`,
   `|MW_tors| = 2`, `reg = 1`) and a rank-2 elliptic `p = 3` surface (`E_6^3`, `det(T) = 27`,
   `|MW_tors| = 3`, `reg = 3`) both yield `sigma = 1`.
-/

namespace OMA.S_mo_247014

/-- Prime element property in `Nat`: `p >= 2` and `p | a * b -> p | a \/ p | b`. -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ a b : Nat, p ∣ a * b → p ∣ a ∨ p ∣ b

/-- Exact `p`-adic valuation `v_p(n) = k`: `n = p^k * m` with `¬ (p ∣ m)`. -/
def PadicVal (p n k : Nat) : Prop :=
  ∃ m : Nat, n = p ^ k * m ∧ ¬ (p ∣ m)

/-- Sum of a finite list of natural numbers (for fiber ranks `sum_v (m_v - 1)`). -/
def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

/-- Product of a finite list of natural numbers (for trivial lattice discriminant `prod_v d_v`). -/
def listProd : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProd xs

/-- Lattice and Mordell-Weil invariants of a Jacobian elliptic supersingular K3 surface `X -> P^1`
    in prime characteristic `p`:
    - `sigma`: Artin invariant (`|disc(NS(X))| = p^(2 * sigma)`, `1 <= sigma <= 10`);
    - `fiberRanks`: ranks `m_v - 1` of the ADE root lattices of reducible fibers;
    - `fiberDiscs`: discriminants `d_v` of the ADE root lattices of reducible fibers;
    - `mwRank`: rank of the Mordell-Weil group `MW(X)`;
    - `torsOrder`: order `|MW(X)_tors|` of the Mordell-Weil torsion subgroup;
    - `detTsat`: absolute discriminant `|det(T^sat)|` of the saturated trivial lattice;
    - `regNum`, `regDen`: positive numerator and denominator of the Mordell-Weil regulator
      `reg(MW(X)) = regNum / regDen`, linked to `NS(X)` by the finite-index and orthogonal
      height-pairing identities. -/
structure EllipticSSK3 (p : Nat) where
  sigma : Nat
  sigma_bounds : 1 ≤ sigma ∧ sigma ≤ 10
  fiberRanks : List Nat
  fiberDiscs : List Nat
  mwRank : Nat
  torsOrder : Nat
  detTsat : Nat
  regNum : Nat
  regDen : Nat
  shioda_tate_rank : mwRank + (2 + listSum fiberRanks) = 22
  index_disc_formula : listProd fiberDiscs = torsOrder * torsOrder * detTsat
  orth_height_formula : p ^ (2 * sigma) * regDen = detTsat * regNum

theorem main :
    (∀ (p n k₁ k₂ : Nat), IsPrimeNat p → PadicVal p n k₁ → PadicVal p n k₂ → k₁ = k₂) ∧
    (∀ (p a b k₁ k₂ : Nat), IsPrimeNat p →
      PadicVal p a k₁ → PadicVal p b k₂ → PadicVal p (a * b) (k₁ + k₂)) ∧
    (∀ (p : Nat) (X : EllipticSSK3 p),
      X.mwRank + listSum X.fiberRanks = 20 ∧
      X.torsOrder * X.torsOrder * p ^ (2 * X.sigma) * X.regDen =
        listProd X.fiberDiscs * X.regNum) ∧
    (∀ (p : Nat) (hp : IsPrimeNat p) (X : EllipticSSK3 p)
      (vT vTors vNum vDen : Nat),
      PadicVal p (listProd X.fiberDiscs) vT →
      PadicVal p X.torsOrder vTors →
      PadicVal p X.regNum vNum →
      PadicVal p X.regDen vDen →
      2 * X.sigma + 2 * vTors + vDen = vT + vNum ∧
      X.sigma = (vT + vNum - vDen - 2 * vTors) / 2) ∧
    (∀ (p : Nat) (hp : IsPrimeNat p) (X : EllipticSSK3 p) (vT vTors : Nat),
      X.regNum = 1 → X.regDen = 1 →
      PadicVal p (listProd X.fiberDiscs) vT →
      PadicVal p X.torsOrder vTors →
      2 * X.sigma + 2 * vTors = vT) ∧
    (∃ (X₂ : EllipticSSK3 2) (X₃ : EllipticSSK3 3),
      X₂.fiberRanks = [16, 4] ∧ X₂.fiberDiscs = [4, 4] ∧ X₂.mwRank = 0 ∧ X₂.sigma = 1 ∧
      X₃.fiberRanks = [6, 6, 6] ∧ X₃.fiberDiscs = [3, 3, 3] ∧ X₃.mwRank = 2 ∧ X₃.sigma = 1) := by
  sorry

end OMA.S_mo_247014
