import Mathlib.FieldTheory.RatFunc.Basic

namespace OMA.S_mo_248241

/-!
Galois-equivariant function field extensions and twisted Galois descent for mo-248241:
Given a field K with a field involution conj : K ->+* K, an element I in K with
I^2 = -1 and conj(I) = -I, whose fixed subfield k = K^conj satisfies a^2 + b^2 != -1
(e.g. C/R or Q(i)/Q):
1. Existence and uniqueness of the twisted Galois involution sigma : K(t) ->+* K(t)
   extending conj on K with sigma(t) = -1/t (so t * sigma(t) = -1) and explicit
   rational-function action sigma(f(t)/g(t)) = f^conj(-1/t) / g^conj(-1/t).
2. Exact Galois descent decomposition K(t) = K(t)^sigma + I * K(t)^sigma (uniquely).
3. Explicit sigma-invariant generators X = (t - t^{-1})/2 and Y = I*(t + t^{-1})/2
   satisfying the Brauer-Severi conic equation X^2 + Y^2 + 1 = 0 and recovering
   t = X - I*Y and sigma(t) = X + I*Y linearly over K.
4. Contrast with the untwisted Galois involution sigma_0(f(t)/g(t)) = f^conj(t)/g^conj(t),
   which fixes t and satisfies t * sigma_0(t) != -1.
5. Non-triviality of the Mobius 1-cocycle M = [[0, -1], [1, 0]] in H^1(Gal(K/k), PGL_2(K)):
   M * conj(M) = -I_2, and M cannot be written as a coboundary A * M = lambda * conj(A)
   for any invertible 2x2 matrix A over K and nonzero lambda in K.
-/

/-- Canonical inclusion of constants K ->+* K(t). -/
noncomputable abbrev rfC (K : Type) [Field K] : K →+* RatFunc K :=
  algebraMap K (RatFunc K)

/-- Indeterminate t in the rational function field K(t). -/
noncomputable abbrev rfX (K : Type) [Field K] : RatFunc K :=
  algebraMap (Polynomial K) (RatFunc K) Polynomial.X

/-- 2x2 matrix multiplication on pairs of pairs ((a, b), (c, d)) over K. -/
def matMul2 {K : Type} [Field K] (A B : (K × K) × (K × K)) : (K × K) × (K × K) :=
  ((A.1.1 * B.1.1 + A.1.2 * B.2.1, A.1.1 * B.1.2 + A.1.2 * B.2.2),
   (A.2.1 * B.1.1 + A.2.2 * B.2.1, A.2.1 * B.1.2 + A.2.2 * B.2.2))

/-- Entrywise application of conj to a 2x2 matrix over K. -/
def matConj2 {K : Type} [Field K] (conj : K →+* K) (A : (K × K) × (K × K)) :
    (K × K) × (K × K) :=
  ((conj A.1.1, conj A.1.2), (conj A.2.1, conj A.2.2))

/-- Scalar multiplication on 2x2 matrices over K. -/
def matScale2 {K : Type} [Field K] (c : K) (A : (K × K) × (K × K)) : (K × K) × (K × K) :=
  ((c * A.1.1, c * A.1.2), (c * A.2.1, c * A.2.2))

theorem main :
    ∀ (K : Type) [Field K] (conj : K →+* K) (I : K),
      (∀ c : K, conj (conj c) = c) →
      I * I = -1 →
      conj I = -I →
      (∀ a b : K, conj a = a → conj b = b → a * a + b * b ≠ -1) →
      (∃ σ : RatFunc K →+* RatFunc K,
        (∀ c : K, σ (rfC K c) = rfC K (conj c)) ∧
        σ (rfX K) = -(rfX K)⁻¹ ∧
        rfX K * σ (rfX K) = -1 ∧
        (∀ r : RatFunc K, σ (σ r) = r) ∧
        (∀ f g : Polynomial K, g ≠ 0 →
          σ (algebraMap (Polynomial K) (RatFunc K) f /
             algebraMap (Polynomial K) (RatFunc K) g) =
          Polynomial.eval₂ ((rfC K).comp conj) (-(rfX K)⁻¹) f /
          Polynomial.eval₂ ((rfC K).comp conj) (-(rfX K)⁻¹) g) ∧
        (∀ τ : RatFunc K →+* RatFunc K,
          (∀ c : K, τ (rfC K c) = rfC K (conj c)) →
          τ (rfX K) = -(rfX K)⁻¹ →
          τ = σ) ∧
        (∀ r : RatFunc K,
          ∃ r₁ r₂ : RatFunc K,
            σ r₁ = r₁ ∧ σ r₂ = r₂ ∧ r = r₁ + rfC K I * r₂ ∧
            ∀ s₁ s₂ : RatFunc K,
              σ s₁ = s₁ → σ s₂ = s₂ → r = s₁ + rfC K I * s₂ →
              s₁ = r₁ ∧ s₂ = r₂) ∧
        (let X : RatFunc K := (rfX K - (rfX K)⁻¹) / rfC K 2
         let Y : RatFunc K := rfC K I * (rfX K + (rfX K)⁻¹) / rfC K 2
         σ X = X ∧ σ Y = Y ∧
         X * X + Y * Y + 1 = 0 ∧
         X - rfC K I * Y = rfX K ∧
         X + rfC K I * Y = σ (rfX K))) ∧
      (∃ σ₀ : RatFunc K →+* RatFunc K,
        (∀ c : K, σ₀ (rfC K c) = rfC K (conj c)) ∧
        σ₀ (rfX K) = rfX K ∧
        (∀ r : RatFunc K, σ₀ (σ₀ r) = r) ∧
        rfX K * σ₀ (rfX K) ≠ -1) ∧
      (let M : (K × K) × (K × K) := ((0, -1), (1, 0))
       matMul2 M (matConj2 conj M) = ((-1, 0), (0, -1)) ∧
       ¬ ∃ (A : (K × K) × (K × K)) (lam : K),
         A.1.1 * A.2.2 - A.1.2 * A.2.1 ≠ 0 ∧
         lam ≠ 0 ∧
         matMul2 A M = matScale2 lam (matConj2 conj A)) := by
  sorry

end OMA.S_mo_248241
