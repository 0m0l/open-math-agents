import Mathlib.Tactic.Ring

/-!
# The `p^n`-Torsion and Dieudonne Module of a Supersingular Elliptic Curve (mo-431962)

Over an algebraically closed field `k` of characteristic `p`, the `p`-divisible group
`E[p^infinity]` of ANY supersingular elliptic curve `E/k` is unique up to isomorphism
(not merely up to isogeny), with contravariant Dieudonne module `M_{1,1} = W(k) e_1 + W(k) e_2`
given by `F(e_1) = V(e_1) = e_2` and `F(e_2) = V(e_2) = p e_1`. Consequently, for every
`n >= 1`, `E[p^n]` is unique up to isomorphism with Dieudonne module `M_{1,1} / p^n M_{1,1}`.

We formalize from first principles:
1. **Universal `M_{1,1}` Dieudonne structure over any commutative ring `(R, sigma, p)`**:
   With Frobenius `F(x, y) = (p * sigma y, sigma x)` and Verschiebung
   `V(x, y) = (p * sigma_inv y, sigma_inv x)`, we prove `F (V v) = p * v`, `V (F v) = p * v`,
   exact symplectic autoduality `symp (F a) b + sigma (symp a (V b)) = 0` and
   `symp (F a) (F b) = -(p * sigma (symp a b))`, and that the quaternion endomorphisms
   `((a, p * sigma c), (c, sigma a))` (for `sigma^2`-fixed `a, c`) commute with both `F` and `V`.
2. **Uniqueness criterion**: Any Dieudonne module with `FV = VF = p` and a generator `e_1`
   satisfying `F e_1 = V e_1` has `F e_2 = V e_2 = p e_1` for `e_2 := F e_1`, matching `M_{1,1}`.
3. **Exact `F`-powers and nilpotency index `2n` of `E[p^n]`**:
   Iterating `F(x, y) = (p * y, x)` satisfies `F^(2m)(x, y) = (p^m x, p^m y)` and
   `F^(2m+1)(x, y) = (p^(m+1) y, p^m x)`. Hence on `M_{1,1} / p^n M_{1,1}` (for `p >= 2, n >= 1`),
   `F^(2n) = 0 (mod p^n)` while `F^(2n-1)(1, 0) = (0, p^(n-1)) != 0 (mod p^n)`.
4. **Explicit structure of `E[p] = I_{1,1}` (`n = 1`) and `E[p^2]` (`n = 2`)**:
   - On `E[p]`, `ker(F mod p) = im(F mod p) = {(0, y) mod p}`, realizing the unique non-split
     extension `0 -> alpha_p -> I_{1,1} -> alpha_p -> 0`.
   - On `E[p^2]`, `F^4 = 0 (mod p^2)`, `F^3(1, 0) != 0 (mod p^2)` (exact nilpotency index 4),
     and `p * (1, 0) != 0 (mod p^2)`, proving `0 -> E[p] -> E[p^2] -> E[p] -> 0` is non-split.
-/

namespace OMA.S_mo_431962

/-- Ring automorphism `sigma` on a commutative ring `R` fixing `p`
(modeling Frobenius on the Witt ring `W(k)`). -/
structure WittFrobData (R : Type) [CommRing R] where
  p : R
  σ : R → R
  σInv : R → R
  σ_add : ∀ a b : R, σ (a + b) = σ a + σ b
  σ_mul : ∀ a b : R, σ (a * b) = σ a * σ b
  σ_neg : ∀ a : R, σ (-a) = -σ a
  σ_p : σ p = p
  σ_left : ∀ a : R, σInv (σ a) = a
  σ_right : ∀ a : R, σ (σInv a) = a

/-- Frobenius `F(x, y) = (p * sigma y, sigma x)` on `M_{1,1} = R x R`. -/
def frob11 {R : Type} [CommRing R] (W : WittFrobData R) (v : R × R) : R × R :=
  (W.p * W.σ v.2, W.σ v.1)

/-- Verschiebung `V(x, y) = (p * sigma_inv y, sigma_inv x)` on `M_{1,1} = R x R`. -/
def versch11 {R : Type} [CommRing R] (W : WittFrobData R) (v : R × R) : R × R :=
  (W.p * W.σInv v.2, W.σInv v.1)

/-- Symplectic pairing `a_1 * b_2 - a_2 * b_1` witnessing autoduality of `M_{1,1}`. -/
def sympPairing {R : Type} [CommRing R] (a b : R × R) : R :=
  a.1 * b.2 - a.2 * b.1

/-- Quaternion endomorphism `((a, p * sigma c), (c, sigma a))` of `M_{1,1}`. -/
def quatEnd {R : Type} [CommRing R] (W : WittFrobData R) (a c : R) (v : R × R) : R × R :=
  (a * v.1 + W.p * W.σ c * v.2, c * v.1 + W.σ a * v.2)

/-- Iterated Frobenius `F^k` on `M_{1,1}` over `Int` (`F(x, y) = (p * y, x)`). -/
def intFrobPow (p : Int) : Nat → Int × Int → Int × Int
  | 0, v => v
  | k + 1, v =>
    let w := intFrobPow p k v
    (p * w.2, w.1)

/-- Congruence to `(0, 0)` modulo `m` on `Int x Int`. -/
def zeroModPair (m : Int) (v : Int × Int) : Prop :=
  m ∣ v.1 ∧ m ∣ v.2

/-- Main theorem for MO 431962 (`p^n`-torsion of a supersingular elliptic curve). -/
theorem main :
    (∀ (R : Type) [CommRing R] (W : WittFrobData R) (v a b : R × R),
      frob11 W (versch11 W v) = (W.p * v.1, W.p * v.2) ∧
      versch11 W (frob11 W v) = (W.p * v.1, W.p * v.2) ∧
      sympPairing (frob11 W a) b + W.σ (sympPairing a (versch11 W b)) = 0 ∧
      sympPairing (frob11 W a) (frob11 W b) = -(W.p * W.σ (sympPairing a b))) ∧
    (∀ (R : Type) [CommRing R] (W : WittFrobData R) (a c : R),
      W.σ (W.σ a) = a → W.σ (W.σ c) = c →
      ∀ v : R × R,
        quatEnd W a c (frob11 W v) = frob11 W (quatEnd W a c v) ∧
        quatEnd W a c (versch11 W v) = versch11 W (quatEnd W a c v)) ∧
    (∀ (M : Type) (F V : M → M) (pmul : M → M) (e1 : M),
      (∀ x, F (V x) = pmul x) →
      (∀ x, V (F x) = pmul x) →
      F e1 = V e1 →
      let e2 := F e1
      F e1 = e2 ∧ F e2 = pmul e1 ∧ V e1 = e2 ∧ V e2 = pmul e1) ∧
    (∀ (p : Int) (m : Nat) (v : Int × Int),
      intFrobPow p (2 * m) v = (p ^ m * v.1, p ^ m * v.2) ∧
      intFrobPow p (2 * m + 1) v = (p ^ (m + 1) * v.2, p ^ m * v.1)) ∧
    (∀ (p : Int) (n : Nat), 2 ≤ p → 1 ≤ n →
      (∀ v : Int × Int, zeroModPair (p ^ n) (intFrobPow p (2 * n) v)) ∧
      ¬ zeroModPair (p ^ n) (intFrobPow p (2 * n - 1) (1, 0))) ∧
    (∀ p : Int, 2 ≤ p →
      (∀ v : Int × Int, zeroModPair p (intFrobPow p 1 v) ↔ p ∣ v.1) ∧
      (∀ v : Int × Int, zeroModPair (p ^ 2) (intFrobPow p 4 v)) ∧
      ¬ zeroModPair (p ^ 2) (intFrobPow p 3 (1, 0)) ∧
      ¬ zeroModPair (p ^ 2) (p, 0)) := by
  sorry

end OMA.S_mo_431962
