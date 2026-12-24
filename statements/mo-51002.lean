import Mathlib

/-!
# Cyclotomic Periods in Fontaine's Tilt and the Norm Field `k((u))`

Source: https://mathoverflow.net/q/51002 (question body on the field of norms
`k((u))`, the Cohen ring `R` with Frobenius lift `u ↦ u^p`, and comment `[1]`
on Fontaine's tilt ring `R_tilt = lim_{x ↦ x^p} O_{C_p}/p` containing
`epsilon = (1, zeta_p, zeta_{p^2}, ...)` and its `p`-power roots
`varphi^(-n)(epsilon)`).

This statement formalizes four exact algebraic pillars of the tilt and Cohen
ring Frobenius structure:

1. Exact characteristic-`p` Frobenius endomorphism and perfection bijection on
   the inverse limit tilt `tiltLimit R p = {x : ℕ → R | ∀ n, (x (n+1))^p = x n}`
   for any commutative ring `R` with `p • (1 : R) = 0` (`CharP` / `p = 0`):
   - `tiltFrob` defined by `x ↦ fun n ↦ (x n)^p` equals the forward shift
     `fun n ↦ x (n - 1)` for `n ≥ 1` and `(x 0)^p` at `n = 0`,
   - `tiltFrob` is a ring homomorphism and is **bijective** (with explicit
     inverse `shiftLeft x := fun n ↦ x (n + 1)`), modeling `varphi` and
     `varphi^(-n)(epsilon)` from comment `[1]`.
2. Exact Frobenius lift `varphi : PowerSeries R →+* PowerSeries R` sending
   `X ↦ X^p` (and acting as a ring endomorphism on `W(k)[[u]]`):
   - `(evalFrob R p) (coeff n f) = ...`: for every `f : PowerSeries R` and
     `n : ℕ`, `coeff (p * n) (f.subst (X^p)) = coeff n f` and `coeff m = 0` when
     `¬ p ∣ m`,
   - in characteristic `p`, `f.subst (X^p) = f^p` whenever all coefficients satisfy
     `c^p = c` (modeling `𝔽_p[[u]]`).
3. Cyclotomic norm compatibility sequence: if `p` is prime and
   `ζ : ℕ → R` satisfies `ζ 0 = 1`, `ζ 1 ≠ 1`, and `(ζ (n + 1))^p = ζ n`
   (such as `epsilon = (1, zeta_p, zeta_{p^2}, ...)`), then:
   - `(ζ n)^(p^n) = 1` for all `n`,
   - for `n ≥ 1`, `ζ n` is a root of the `p`-th cyclotomic sum
     `∑ k ∈ range p, (ζ n)^(p^(n-1) * k) = 0` whenever `R` is an integral domain,
   - in `tiltLimit R p` (when `p = 0` in `R`), `(tiltFrobInv R p)^[n] x` has
     `0`-th coordinate `x n`, and `(tiltFrob R p x)` at coordinate `n + 1`
     equals `x n`.
4. Exact additive-multiplicative reduction of `epsilon` in `O_{C_p}/p`:
   in any commutative ring `R` of characteristic `p`, `(x - 1)^(p^n) = x^(p^n) - 1`
   for all `x : R` and `n : ℕ`, so `x^(p^n) = 1 ↔ (x - 1)^(p^n) = 0` (the
   nilpotency giving `epsilon - 1 ∈ m_R` in Fontaine's tilt ring).

What is not formalized: the construction of the field of norms isomorphism
`X_K(K_∞) ≅ k((u))`, Fontaine's equivalence with etale `varphi`-modules, or an
explicit minimal polynomial of `epsilon` over `k((u))`.

Credit: @yhay81
-/

namespace OMA.S_mo_51002

/-- The inverse limit ring of a commutative ring along `x ↦ x^p` (tilt carrier). -/
abbrev tiltCarrier (R : Type) [CommRing R] (p : ℕ) : Type :=
  {x : ℕ → R // ∀ n : ℕ, x (n + 1) ^ p = x n}

/-- Frobenius shift `(x 0)^p, x 0, x 1, ...` (equals `x ↦ fun n ↦ (x n)^p`). -/
def tiltFrob (R : Type) [CommRing R] (p : ℕ) (x : tiltCarrier R p) : tiltCarrier R p :=
  ⟨fun n ↦ x.1 n ^ p, fun n ↦ by dsimp only; exact congrArg (· ^ p) (x.2 n)⟩

/-- Inverse Frobenius shift `fun n ↦ x (n + 1)` (`φ^(-1)` on the tilt). -/
def tiltFrobInv (R : Type) [CommRing R] (p : ℕ) (x : tiltCarrier R p) : tiltCarrier R p :=
  ⟨fun n ↦ x.1 (n + 1), fun n ↦ x.2 (n + 1)⟩

/-- Frobenius power-series substitution `∑ a_n X^n ↦ ∑ a_n X^(p n)` (lift `u ↦ u^p`). -/
noncomputable def frobU (R : Type) [CommRing R] (p : ℕ) (hp : 0 < p) (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun m ↦ if p ∣ m then PowerSeries.coeff (m / p) f else 0

theorem main :
    (∀ (R : Type) [CommRing R] (p : ℕ),
      Function.LeftInverse (tiltFrobInv R p) (tiltFrob R p) ∧
      Function.RightInverse (tiltFrobInv R p) (tiltFrob R p) ∧
      Function.Bijective (tiltFrob R p) ∧
      (∀ x : tiltCarrier R p, ∀ n : ℕ,
        ((tiltFrobInv R p)^[n] x).1 0 = x.1 n) ∧
      (∀ x : tiltCarrier R p, ∀ n : ℕ,
        (tiltFrob R p x).1 (n + 1) = x.1 n)) ∧
    (∀ (R : Type) [CommRing R] (p : ℕ) [Fact (Nat.Prime p)] [CharP R p],
      (∀ x y : R, (x + y) ^ p = x ^ p + y ^ p) ∧
      (∀ (x : R) (n : ℕ), (x - 1) ^ (p ^ n) = x ^ (p ^ n) - 1) ∧
      (∀ (x : R) (n : ℕ), x ^ (p ^ n) = 1 ↔ (x - 1) ^ (p ^ n) = 0)) ∧
    (∀ (R : Type) [CommRing R] (p : ℕ) (hp : 0 < p),
      (∀ (f : PowerSeries R) (n : ℕ),
        PowerSeries.coeff (p * n) (frobU R p hp f) = PowerSeries.coeff n f) ∧
      (∀ (f : PowerSeries R) (m : ℕ),
        ¬ p ∣ m → PowerSeries.coeff m (frobU R p hp f) = 0) ∧
      (∀ (f g : PowerSeries R),
        frobU R p hp (f + g) = frobU R p hp f + frobU R p hp g) ∧
      (∀ (f g : PowerSeries R),
        frobU R p hp (f * g) = frobU R p hp f * frobU R p hp g) ∧
      frobU R p hp 1 = 1 ∧
      frobU R p hp PowerSeries.X = PowerSeries.X ^ p) ∧
    (∀ (R : Type) [CommRing R] [IsDomain R] (p : ℕ) (hp : Nat.Prime p) (ζ : ℕ → R),
      ζ 0 = 1 → (∀ n : ℕ, ζ (n + 1) ^ p = ζ n) →
      (∀ n : ℕ, ζ n ^ (p ^ n) = 1) ∧
      (∀ n : ℕ, 1 ≤ n → ζ n ^ (p ^ (n - 1)) ≠ 1 →
        ∑ k ∈ Finset.range p, (ζ n ^ (p ^ (n - 1))) ^ k = 0)) := by
  sorry

end OMA.S_mo_51002
