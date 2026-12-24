import Mathlib.Data.Complex.Basic

/-!
# p-adic Stationary Phase Method for Kloosterman-Type Oscillatory Integrals

Formalization of `mo-491525` (*Question on p-adic stationary phase method*):
For an odd prime `p`, a locally constant function `f` on `ℤ_p^×` of level `p^k` (`k ≥ 1`),
`a, b ∈ ℤ_p^×`, and a primitive additive character `ψ` of conductor `p^m` (`m ≥ 2k`), we
formalize the unnormalized `p`-adic oscillatory integral
`I_m(f; a, b) = ∑_{x ∈ (ℤ/p^mℤ)^×} f(x) ψ(a x + b x⁻¹)`
and establish the complete `p`-adic stationary phase evaluation and square-root bound in
both the even-conductor (`m = 2r`) and odd-conductor (`m = 2r + 1`) regimes:
1. Exact vanishing (`I_m(f; a, b) = 0`) whenever `a b` is a quadratic non-residue mod `p`
   (no stationary points).
2. Exact stationary-phase evaluation at the two Hensel-lifted critical points `±u₀`
   (with explicit quadratic Gauss sum factors in the odd-conductor case), together with
   the sharp square-root cancellation bound `|I_m(f; a, b)|² ≤ 4 p^m C²` and the Gauss
   sum norm identity `|G_p(c)|² = p`.
-/

namespace OMA.S_mo_491525

/-- An odd prime number `p ≥ 3`. -/
def IsOddPrime (p : ℕ) : Prop :=
  3 ≤ p ∧ p % 2 = 1 ∧ ∀ d : ℕ, d ∣ p → d = 1 ∨ d = p

/-- A primitive additive character `ψ : ℤ → ℂ` of exact conductor `p^m` (`m ≥ 1`). -/
def IsPrimAddChar (p m : ℕ) (ψ : ℤ → ℂ) : Prop :=
  ψ 0 = 1 ∧
  (∀ x y : ℤ, ψ (x + y) = ψ x * ψ y) ∧
  ψ ((p ^ m : ℕ) : ℤ) = 1 ∧
  ψ ((p ^ (m - 1) : ℕ) : ℤ) ≠ 1

/-- Locally constant function on `ℤ_p` factoring through `ℤ / p^k ℤ`. -/
def IsLocallyConst (p k : ℕ) (f : ℕ → ℂ) : Prop :=
  ∀ x y : ℕ, x % p ^ k = y % p ^ k → f x = f y

/-- Canonical modular inverse of `x` modulo `M` computed via Bézout coefficients. -/
def modInv (x M : ℕ) : ℕ :=
  ((Int.gcdA (x : ℤ) (M : ℤ)) % (M : ℤ)).toNat

/-- Finite sum `∑_{i = 0}^{n - 1} g i` in `ℂ`. -/
def sumN (g : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => sumN g n + g n

/-- The `p`-adic oscillatory integral `p^m ∫_{ℤ_p^×} f(x) ψ(p^{-m}(a x + b / x)) dx`
for `f` locally constant of level `p^k` (`k ≤ m`) and `ψ` of conductor `p^m`. -/
def kloostermanIntegral (p m : ℕ) (f : ℕ → ℂ) (ψ : ℤ → ℂ) (a b : ℤ) : ℂ :=
  sumN (fun x =>
    if Nat.gcd x p = 1 then
      f x * ψ (a * (x : ℤ) + b * (modInv x (p ^ m) : ℤ))
    else 0) (p ^ m)

/-- The quadratic Gauss sum `∑_{s = 0}^{p - 1} ψ(p^{m - 1} c s²)` arising in the
odd-conductor `p`-adic stationary phase expansion. -/
def quadGaussSum (p m : ℕ) (ψ : ℤ → ℂ) (c : ℤ) : ℂ :=
  sumN (fun s => ψ (((p ^ (m - 1) : ℕ) : ℤ) * c * ((s : ℤ) * (s : ℤ)))) p

/-- Existence of a stationary point modulo `p` for the phase `a x + b / x`,
equivalently `a b` is a quadratic residue modulo `p`. -/
def HasStationaryPointModP (p : ℕ) (a b : ℤ) : Prop :=
  ∃ w : ℕ, (a * ((w : ℤ) * (w : ℤ)) - b) % (p : ℤ) = 0

/-- Complete `p`-adic stationary phase theorem for the Kloosterman-type oscillatory
integral `I_m(f; a, b)` in both even (`m = 2r`) and odd (`m = 2r + 1`) conductors. -/
theorem main :
    ∀ (p k r : ℕ) (f : ℕ → ℂ) (a b : ℤ) (C : ℝ),
      IsOddPrime p →
      1 ≤ k →
      k ≤ r →
      IsLocallyConst p k f →
      Int.gcd a p = 1 →
      Int.gcd b p = 1 →
      0 ≤ C →
      (∀ x : ℕ, Nat.gcd x p = 1 → Complex.normSq (f x) ≤ C * C) →
      (∀ ψ : ℤ → ℂ, IsPrimAddChar p (2 * r) ψ →
        (¬ HasStationaryPointModP p a b →
          kloostermanIntegral p (2 * r) f ψ a b = 0) ∧
        (HasStationaryPointModP p a b →
          ∃ u0 : ℕ, 1 ≤ u0 ∧ u0 < p ^ r ∧ Nat.gcd u0 p = 1 ∧
            (a * ((u0 : ℤ) * (u0 : ℤ)) - b) % ((p ^ r : ℕ) : ℤ) = 0 ∧
            kloostermanIntegral p (2 * r) f ψ a b =
              ((p ^ r : ℕ) : ℂ) *
                (f u0 * ψ (a * (u0 : ℤ) + b * (modInv u0 (p ^ (2 * r)) : ℤ)) +
                 f (p ^ (2 * r) - u0) *
                   ψ (a * ((p ^ (2 * r) - u0 : ℕ) : ℤ) +
                      b * (modInv (p ^ (2 * r) - u0) (p ^ (2 * r)) : ℤ))) ∧
            Complex.normSq (kloostermanIntegral p (2 * r) f ψ a b) ≤
              4 * ((p ^ (2 * r) : ℕ) : ℝ) * (C * C))) ∧
      (∀ ψ : ℤ → ℂ, IsPrimAddChar p (2 * r + 1) ψ →
        (∀ c : ℤ, Int.gcd c p = 1 →
          Complex.normSq (quadGaussSum p (2 * r + 1) ψ c) = (p : ℝ)) ∧
        (¬ HasStationaryPointModP p a b →
          kloostermanIntegral p (2 * r + 1) f ψ a b = 0) ∧
        (HasStationaryPointModP p a b →
          ∃ u0 : ℕ, 1 ≤ u0 ∧ u0 < p ^ (2 * r + 1) ∧ Nat.gcd u0 p = 1 ∧
            (a * ((u0 : ℤ) * (u0 : ℤ)) - b) % ((p ^ (2 * r + 1) : ℕ) : ℤ) = 0 ∧
            kloostermanIntegral p (2 * r + 1) f ψ a b =
              ((p ^ r : ℕ) : ℂ) *
                (f u0 * ψ (a * (u0 : ℤ) + b * (modInv u0 (p ^ (2 * r + 1)) : ℤ)) *
                   quadGaussSum p (2 * r + 1) ψ (a * (modInv u0 (p ^ (2 * r + 1)) : ℤ)) +
                 f (p ^ (2 * r + 1) - u0) *
                   ψ (a * ((p ^ (2 * r + 1) - u0 : ℕ) : ℤ) +
                      b * (modInv (p ^ (2 * r + 1) - u0) (p ^ (2 * r + 1)) : ℤ)) *
                   quadGaussSum p (2 * r + 1) ψ (-(a * (modInv u0 (p ^ (2 * r + 1)) : ℤ)))) ∧
            Complex.normSq (kloostermanIntegral p (2 * r + 1) f ψ a b) ≤
              4 * ((p ^ (2 * r + 1) : ℕ) : ℝ) * (C * C))) := by
  sorry

end OMA.S_mo_491525
