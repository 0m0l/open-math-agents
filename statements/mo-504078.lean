import Mathlib.Algebra.Algebra.Rat

/-!
# Mumford-Knudsen expansion for higher Chern classes (MO 504078)

Let `f : X → B` be a smooth projective faithfully flat family of relative
dimension `d` over `ℂ`, and let `L` be an `f`-ample divisor on `X`. For `q`
sufficiently large, Grothendieck-Riemann-Roch expresses each homogeneous
component of the Chern character of `f_* O_X(qL)` in the rational Chow ring
`A^*(B)_ℚ` as a polynomial in `q` of degree at most `d + m`:
`ch_m(q) = ∑_{r=0}^{d+m} (q^r / r!) • α_{m, r}`,
where `α_{m, r} = f_*(c_1(L)^r · td_{d + m - r}(T_{X/B}))`.
The higher Chern classes `c_k(q)` are determined from the power sums
`p_j(q) = j! • ch_j(q)` via Newton's identities.

We formalize that for every `k ≥ 1`:
1. `c_k(q)` admits a polynomial Mumford-Knudsen expansion in `q` of degree
   at most `k * (d + 1)`, and when `d ≥ 1` its top-degree coefficient at
   `q^{k(d+1)}` is `(1 / k!) • ((1 / (d + 1)!) • α_{1, d + 1})^k`.
2. Explicitly for `k = 2`, `c_2(q) = (1/2) • ch_1(q)^2 - ch_2(q)`.
3. For every `d ≥ 1` and `k ≥ 1`, the degree bound `k * (d + 1)` is sharp.
-/

namespace OMA.S_mo_504078

/-- Factorial on natural numbers. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Finite sum `f 0 + f 1 + ... + f (n - 1)` in a commutative ring. -/
def sumFin {A : Type} [CommRing A] : Nat → (Nat → A) → A
  | 0, _ => 0
  | n + 1, f => sumFin n f + f n

/-- Evaluate a polynomial of degree at most `deg` with coefficients `coeffs` at `q`. -/
def evalPoly {A : Type} [CommRing A] [Algebra ℚ A] (coeffs : Nat → A) (deg : Nat) (q : ℚ) : A :=
  sumFin (deg + 1) (fun r => (q ^ r) • coeffs r)

/-- Grothendieck-Riemann-Roch pushforward datum in a commutative `ℚ`-algebra `A`
modeling the rational Chow ring `A^*(B)_ℚ` of the base. -/
structure GRRDatum (A : Type) [CommRing A] [Algebra ℚ A] where
  /-- Relative dimension `d = dim X - dim B` of the family `f : X → B`. -/
  relDim : Nat
  /-- Pushforward classes `α_{m, r} = f_*(c_1(L)^r · td_{d + m - r}(T_{X/B}))`. -/
  alpha : Nat → Nat → A

/-- Degree-`m` Chern character `ch_m(f_* O_X(qL))` given by Grothendieck-Riemann-Roch. -/
def chernChar {A : Type} [CommRing A] [Algebra ℚ A]
    (D : GRRDatum A) (m : Nat) (q : ℚ) : A :=
  sumFin (D.relDim + m + 1) (fun r => (q ^ r / (fact r : ℚ)) • D.alpha m r)

/-- Power sum `p_j(q) = j! • ch_j(q)` associated with the Chern character. -/
def powerSum {A : Type} [CommRing A] [Algebra ℚ A]
    (D : GRRDatum A) (j : Nat) (q : ℚ) : A :=
  (fact j : ℚ) • chernChar D j q

/-- Higher Chern class `c_k(f_* O_X(qL))` determined recursively by Newton's identities:
`c_0 = 1` and `k • c_k = ∑_{j=1}^k (-1)^{j-1} c_{k-j} p_j`. -/
def chernClass {A : Type} [CommRing A] [Algebra ℚ A]
    (D : GRRDatum A) : Nat → ℚ → A
  | 0, _ => 1
  | k + 1, q =>
    ((1 : ℚ) / ((k + 1 : Nat) : ℚ)) •
      sumFin (k + 1) (fun i =>
        ((-1 : ℚ) ^ i) • (chernClass D (k - i) q * powerSum D (i + 1) q))

/-- Higher Mumford-Knudsen expansion theorem for `c_k(f_* O_X(qL))`:
1. Every higher Chern class `c_k(q)` is a polynomial in `q` of degree at most
   `k * (d + 1)`, with explicit leading coefficient when `d ≥ 1`.
2. Explicit formula for `c_2(q)` in terms of `ch_1(q)` and `ch_2(q)`.
3. Sharpness of the degree bound `k * (d + 1)` for all `d ≥ 1`, `k ≥ 1`. -/
theorem main :
    (∀ (A : Type) [CommRing A] [Algebra ℚ A] (D : GRRDatum A) (k : Nat),
      ∃ coeffs : Nat → A,
        (∀ q : ℚ, chernClass D k q = evalPoly coeffs (k * (D.relDim + 1)) q) ∧
        (0 < D.relDim →
          coeffs (k * (D.relDim + 1)) =
            ((1 : ℚ) / (fact k : ℚ)) •
              (((1 : ℚ) / (fact (D.relDim + 1) : ℚ)) • D.alpha 1 (D.relDim + 1)) ^ k)) ∧
    (∀ (A : Type) [CommRing A] [Algebra ℚ A] (D : GRRDatum A) (q : ℚ),
      chernClass D 2 q =
        ((1 : ℚ) / 2) • (chernChar D 1 q * chernChar D 1 q) - chernChar D 2 q) ∧
    (∀ d k : Nat, 0 < d → 0 < k →
      ∃ D : GRRDatum ℚ, D.relDim = d ∧
        ∃ coeffs : Nat → ℚ,
          (∀ q : ℚ, chernClass D k q = evalPoly coeffs (k * (d + 1)) q) ∧
          coeffs (k * (d + 1)) ≠ 0) := by
  sorry

end OMA.S_mo_504078
