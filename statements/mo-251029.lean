import Mathlib.Logic.Basic

namespace OMA.S_mo_251029

/-!
# Steenrod-Algebra Obstruction for `[K(Z, 4), HP^infty]` (MO 251029)

The canonical map `HP^infty -> K(Z, 4)` representing a generator of
`H^4(HP^infty; Z) = Z` is a rational homotopy equivalence, whereas integrally
every map `f : K(Z, 4) -> HP^infty` induces the zero map on `H^4(-; Z)` (and
in fact is null-homotopic).

We formalize the core cohomological obstruction from first principles:
1. Inside `H^*(HP^infty; F_p) = F_p[u] -> H^*(CP^infty; F_p) = F_p[t]` (`u |-> -t^2`),
   we compute the total mod-`p` Steenrod power `P(-t^2) = -(t + t^p)^2` for every
   odd prime `p`, proving `P^0(u) = u`, `P^1(u) = c_p * u^((p+1)/2)` with
   `c_p != 0 (mod p)`, and `P^2(u) = u^p`, with all other components vanishing.
2. At `p = 2`, `Sq(-t^2) = t^2 + t^4` (`Sq^4(u) = u^2`, `Sq^2(u) = 0`), and the
   mod-2 naturality congruence `k^2 = k (mod 2)` holds for every integer `k`,
   showing that `p = 2` alone cannot obstruct any `H^4`-degree `k`.
3. For any integer `k : Int` realizing the `H^4`-degree `f^*(u) = k * iota_4` of a
   map `K(Z, 4) -> HP^infty`, compatibility with `P^1` for all odd primes `p`
   (using the `F_p`-linear independence of the indecomposable class `P^1(iota_4)`
   and the decomposable class `iota_4^((p+1)/2)` in `H^(2p+2)(K(Z, 4); F_p)`)
   forces `p | k` for every odd prime `p`, and hence `k = 0` (so `f^* = 0` in all
   positive degrees `4m`, `m >= 1`).
4. By contrast, over `Q`, every nonzero rational scalar defines a graded ring
   automorphism `Q[u] -> Q[iota_4]` sending `u |-> q * iota_4`.
-/

/-- Primality predicate on natural numbers. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Prefix sum helper `∑_{j=0}^{k-1} f j` in `Nat`. -/
def natSum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => natSum k f + f k

/-- Convolution product of formal polynomials over `Z / p Z`. -/
def polyMulMod (p : Nat) (f g : Nat → Nat) (n : Nat) : Nat :=
  (natSum (n + 1) (fun j => f j * g (n - j))) % p

/-- Scalar multiplication of a polynomial over `Z / p Z`. -/
def polyScaleMod (p c : Nat) (f : Nat → Nat) (n : Nat) : Nat :=
  (c * f n) % p

/-- The polynomial `t + t^p` in `F_p[t] = H^*(CP^infty; F_p)`, representing `P(t)`. -/
def steenrodT (p : Nat) (d : Nat) : Nat :=
  if d = 1 then 1 % p else if d = p then 1 % p else 0

/-- The total Steenrod power `P(u)` of the generator `u = -t^2` of
`H^*(HP^infty; F_p) -> H^*(CP^infty; F_p)`, namely `-(t + t^p)^2` mod `p`. -/
def steenrodU (p : Nat) : Nat → Nat :=
  polyScaleMod p (p - 1) (polyMulMod p (steenrodT p) (steenrodT p))

/-- Integer residue modulo a positive natural `p` in `{0, ..., p - 1}`. -/
def intModNat (k : Int) (p : Nat) : Nat :=
  (k % (p : Int)).toNat

/-- An `F_p`-module (modeling `H^(2p+2)(K(Z, 4); F_p)`). -/
structure ModFp (p : Nat) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  smul : Nat → Carrier → Carrier
  smul_mod : ∀ a x, smul (a % p) x = smul a x
  smul_zero_coeff : ∀ x, smul 0 x = zero

/-- Two elements `x1, x2` of an `F_p`-module are `F_p`-linearly independent when
`a * x1 = b * x2` forces `a = 0 (mod p)` and `b = 0 (mod p)`. -/
def PairLinIndep {p : Nat} (M : ModFp p) (x1 x2 : M.Carrier) : Prop :=
  ∀ a b : Nat, M.smul a x1 = M.smul b x2 → a % p = 0 ∧ b % p = 0

/-- Rational number represented as an integer numerator and positive denominator. -/
structure RatPair where
  num : Int
  den : Nat
  den_pos : 0 < den

/-- Rational equivalence relation `a/b = c/d`. -/
def ratEq (r s : RatPair) : Prop :=
  r.num * (s.den : Int) = s.num * (r.den : Int)

/-- Rational multiplication. -/
def ratMul (r s : RatPair) : RatPair where
  num := r.num * s.num
  den := r.den * s.den
  den_pos := Nat.mul_pos r.den_pos s.den_pos

/-- Rational power `r^m`. -/
def ratPow (r : RatPair) : Nat → RatPair
  | 0 => ⟨1, 1, Nat.zero_lt_one⟩
  | m + 1 => ratMul (ratPow r m) r

/-- Main theorem for MO 251029:
1. For every odd prime `p`, the total Steenrod power `P(u) = -(t + t^p)^2` in
   `H^*(CP^infty; F_p)` satisfies `P^0(u) = u` (coeff of `t^2` is `-1 mod p`),
   `P^1(u) = c_p * u^((p+1)/2)` with `c_p = (p - 2) % p != 0` (coeff of `t^(p+1)`),
   `P^2(u) = u^p` (coeff of `t^(2p)` is `-1 mod p`), and all other coefficients vanish.
2. At `p = 2`, `Sq(-t^2) = t^2 + t^4` (`Sq^4(u) = u^2`, `Sq^2(u) = 0`), and every
   integer `k` satisfies the mod-2 naturality congruence `(k * k - k) % 2 = 0`.
3. Integral rigidity (`H^4`-degree vanishes): if `k : Int` satisfies the mod-`p`
   `P^1`-naturality equation in some `F_p`-module with linearly independent
   `P^1(iota_4)` and `iota_4^((p+1)/2)` for every odd prime `p`, then `k = 0`
   (and `k^m = 0` for every `m >= 1`).
4. Rational contrast: every nonzero `q : RatPair` admits a multiplicative inverse
   `qInv` such that `u^m |-> q^m * iota_4^m` and `iota_4^m |-> qInv^m * u^m` are
   mutually inverse graded ring homomorphisms on degree-`4m` rational cohomology. -/
theorem main :
    (∀ p : Nat, IsPrime p → p % 2 = 1 →
      steenrodU p 2 = p - 1 ∧
      steenrodU p (p + 1) = p - 2 ∧
      steenrodU p (p + 1) ≠ 0 ∧
      steenrodU p (2 * p) = p - 1 ∧
      (∀ d : Nat, d ≠ 2 → d ≠ p + 1 → d ≠ 2 * p → steenrodU p d = 0)) ∧
    (steenrodU 2 2 = 1 ∧ steenrodU 2 4 = 1 ∧
      (∀ d : Nat, d ≠ 2 → d ≠ 4 → steenrodU 2 d = 0) ∧
      (∀ k : Int, (k * k - k) % 2 = 0)) ∧
    (∀ k : Int,
      (∀ p : Nat, IsPrime p → p % 2 = 1 →
        ∃ (M : ModFp p) (x1 x2 : M.Carrier),
          PairLinIndep M x1 x2 ∧
          M.smul (intModNat k p) x1 =
            M.smul ((steenrodU p (p + 1) * (intModNat k p) ^ ((p + 1) / 2)) % p) x2) →
      k = 0 ∧ ∀ m : Nat, 1 ≤ m → k ^ m = 0) ∧
    (∀ q : RatPair, q.num ≠ 0 →
      ∃ qInv : RatPair,
        ∀ (m : Nat) (c : RatPair),
          ratEq (ratMul (ratPow qInv m) (ratMul (ratPow q m) c)) c ∧
          ratEq (ratMul (ratPow q m) (ratMul (ratPow qInv m) c)) c) := by
  sorry

end OMA.S_mo_251029
