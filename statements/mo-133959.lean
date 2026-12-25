/-
Algebraic de Rham cohomology of a smooth pair (X, Z): residue map and H^1_{dR}(A^1 \ {0})

Source: https://mathoverflow.net/questions/133959
The question compares the algebraic de Rham cohomology of a smooth pair (X, Z)/K
with that of the open complement U = X \ Z via the pole-order filtration
Omega^•_{(X,Z)} -> Omega^•_{(X,Z)}(m Z).

We formalize the exact algebraic-de-Rham derivative, Poincare residue,
log-pole rank balance, and H^1_{dR}(A^1 \ {0}) = K * [dx/x] theorem:
1. Smooth affine line A^1 = Spec K[x] (char K = 0, i.e. [CharZero K]):
   - The algebraic derivative d = Polynomial.derivative : K[x] ->ₗ[K] K[x]
     has ker d = K (constant polynomials, so H^0_{dR}(A^1) ~= K!)
     and is SURJECTIVE (so H^1_{dR}(A^1) = 0, Poincare lemma for A^1!).
2. Punctured affine line U = A^1 \ {0} = Spec K[x, x^{-1}] (LaurentPolynomial K):
   - Define the algebraic Laurent derivative d_L : K[x, x^{-1}] ->ₗ[K] K[x, x^{-1}]
     sending x^n |-> n * x^{n-1} (for all n in Z, with n = 0 giving 0!).
   - Define the Poincare residue functional Res_0 : K[x, x^{-1}] ->ₗ[K] K
     extracting coeff (-1) (the coefficient of dx / x!).
   - Prove over ANY field K of characteristic 0:
     (a) ker d_L = K (constants, so H^0_{dR}(A^1 \ {0}) ~= K!);
     (b) range d_L = ker Res_0 (a Laurent 1-form f dx is exact iff Res_0(f) = 0!);
     (c) Res_0 is surjective (Res_0(T (-1)) = 1), so by the First Isomorphism Theorem:
           H^1_{dR}(A^1 \ {0}) = K[x, x^{-1}] / range d_L  ~=ₗ[K]  K
         (1-dimensional, spanned by the logarithmic pole class [dx / x] = [T (-1)]!).
3. Log-pole complex comparison (exactness for the residue sequence):
   For any smooth pair (X^n, Z^{n-1}) and any 1 <= k <= n, the rank of the
   vector bundle Omega^k_X(log Z) equals C(n, k), and Pascal's identity
     C(n, k) = C(n - 1, k) + C(n - 1, k - 1)
   matches the exact splitting of Omega^k_X(log Z)|_Z into Omega^k_Z and
   (dz/z) wedge Omega^{k-1}_Z (the Poincare residue image of dimension C(n - 1, k - 1)!).
4. Characteristic-p sharpness (why char 0 is needed for algebraic de Rham H^1):
   Over F_p = ZMod p (prime p), the derivative of x^p is p * x^{p-1} = 0, so
   x^p lies in ker d (H^0_{dR}(A^1_{F_p}) is strictly larger than F_p!), and
   x^{p-1} is NOT in range d (H^1_{dR}(A^1_{F_p}) != 0!).

Not formalized: Grothendieck-Deligne comparison H^*_{dR}(U) ~= H^*_{dR}(X, Omega^•(log Z))
for arbitrary higher-dimensional smooth pairs (X, Z).

Conventions: fields live in Type; Laurent 1-forms live in LaurentPolynomial K.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_133959

open LaurentPolynomial

/-- Algebraic derivative on LaurentPolynomial K: T n |-> n * T (n - 1). -/
noncomputable def laurentDeriv (K : Type) [Field K] :
    LaurentPolynomial K →ₗ[K] LaurentPolynomial K :=
  (Finsupp.lsum K fun n : ℤ =>
    ({ toFun := fun c => C ((n : K) * c) * T (n - 1)
       map_add' := fun a b => by rw [mul_add, map_add, add_mul]
       map_smul' := fun r a => by
         dsimp only [RingHom.id_apply]
         rw [smul_eq_mul, LaurentPolynomial.smul_eq_C_mul, ← mul_assoc]
         rw [show C ((n : K) * r * a) = C r * C ((n : K) * a) by
           rw [← map_mul]; congr 1; ring]
         rw [mul_assoc] } : K →ₗ[K] LaurentPolynomial K)).comp
    (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

/-- Poincare residue at 0: extracts the coefficient of T (-1) (i.e. dx / x). -/
noncomputable def resZero (K : Type) [Field K] : LaurentPolynomial K →ₗ[K] K where
  toFun p := p.coeff (-1)
  map_add' a b := by rw [AddMonoidAlgebra.coeff_add]; rfl
  map_smul' c a := AddMonoidAlgebra.coeff_smul_apply c a (-1)

theorem main : (∀ (K : Type) [Field K] [CharZero K], (∀ p : Polynomial K, p.derivative = 0 ↔ p = Polynomial.C (p.coeff 0)) ∧ Function.Surjective (Polynomial.derivative : Polynomial K → Polynomial K)) ∧ (∀ (K : Type) [Field K] [CharZero K], (∀ p : LaurentPolynomial K, laurentDeriv K p = 0 ↔ p = C (p.coeff 0)) ∧ LinearMap.range (laurentDeriv K) = LinearMap.ker (resZero K) ∧ Function.Surjective (resZero K) ∧ Module.finrank K (LaurentPolynomial K ⧸ LinearMap.range (laurentDeriv K)) = 1) ∧ (∀ (n k : ℕ), 1 ≤ k → k ≤ n → Nat.choose n k = Nat.choose (n - 1) k + Nat.choose (n - 1) (k - 1)) ∧ (∀ (p : ℕ) [Fact p.Prime], ((Polynomial.X : Polynomial (ZMod p)) ^ p).derivative = 0 ∧ ¬ ∃ q : Polynomial (ZMod p), q.derivative = (Polynomial.X : Polynomial (ZMod p)) ^ (p - 1)) := by sorry

end OMA.S_mo_133959
