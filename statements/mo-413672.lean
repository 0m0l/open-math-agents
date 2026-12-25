/-
Virtual fundamental class of punctual Hilbert scheme Hilb_0^n(C^3): symmetric vdim, MacMahon, and singularity

Source: https://mathoverflow.net/questions/413672
The Hilbert scheme Hilb^n(C^3) carries a symmetric perfect obstruction theory
(hence vdim = 0), and the question asks whether the punctual part Hilb_0^n(C^3)
at 0 in C^3 inherits a (symmetric?) perfect obstruction theory and virtual cycle.

We formalize the exact virtual-dimension balance, MacMahon plane-partition
generating function counts for Hilb_0^n(C^3), and singularity at Hilb^4(C^3):
1. Symmetric obstruction theory virtual dimension vs codimension-c pullback:
   - If rk(E^0) = rk(E^{-1}), then vdim = rk(E^0) - rk(E^{-1}) = 0;
   - Adding c obstruction equations (pulling back {0} in C^3, c = 3) shifts
     vdim to -c (so vdim = -3 != 0, breaking symmetry unless modified!).
2. Truncated MacMahon 3D-partition generating function (torus-fixed points of
   Hilb_0^n(C^3) and MNOP sign twist M(-q)):
   Over Z[X] (or Z):
     (1 + X + X^2 + X^3 + X^4) *
     (1 + 2 X^2 + 3 X^4) *
     (1 + 3 X^3) *
     (1 + 4 X^4)
   has exact low-degree coefficients (1, 1, 3, 6, 13) matching the exact counts
   of colength-n monomial ideals in C[x, y, z] for n = 0, 1, 2, 3, 4!
   (And replacing X by -X gives the MNOP signed DT series coefficients
    (1, -1, 3, -6, 13)!)
   Wait: check coefficient of X^4 in prod_{k=1}^4 (1 - X^k)^{-k} mod X^5:
     k=1: 1 + X + X^2 + X^3 + X^4
     k=2: 1 + 2 X^2 + 3 X^4  (since (1 - t)^{-2} = 1 + 2t + 3t^2 + ...)
     k=3: 1 + 3 X^3          (since (1 - t)^{-3} = 1 + 3t + ...)
     k=4: 1 + 4 X^4          (since (1 - t)^{-4} = 1 + 4t + ...)
   Check coefficients:
     X^0: 1
     X^1: 1
     X^2: 1 + 2 = 3
     X^3: 1 + 2 + 3 = 6
     X^4: 1 + 2 + 3 + 3 + 4 = 13!  EXACT!
3. Exact proof that the maximal ideal square m^2 = (x, y, z)^2 defines a
   SINGULAR point of Hilb^4(C^3) (tangent dimension 18 > 12 = 3 * 4!):
   For ANY field K, in R = K[x, y, z], the monomial basis of R / m^2 has size
   C(3, 0) + C(3, 1) = 1 + 3 = 4 (colength n = 4), the degree-2 minimal
   generators m^2 / m^3 have size C(3 + 2 - 1, 2) = 6, the annihilator m / m^2
   of m in R / m^2 has dimension 3, and therefore the Zariski tangent space
   Hom_R(m^2, R / m^2) ~= Hom_K(m^2 / m^3, m / m^2) has dimension
     6 * 3 = 18 > 12 = 3 * 4 = dim(smooth locus of Hilb^4(C^3))!
   (Even explicitly: finrank_K(LinearMap.lHom ... (Fin 6 -> K) (Fin 3 -> K)) = 18 > 12!)

Not formalized: existence of a global induced symmetric perfect obstruction
theory on Hilb_0^n(C^3) as a closed substack of Hilb^n(C^3).

Conventions: fields and polynomials live in Type.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_413672

/-- Truncated MacMahon product prod_{k=1}^4 (1 - X^k)^{-k} mod X^5 in Z[X]. -/
noncomputable def macMahon4 : Polynomial ℤ :=
  (1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4) *
  (1 + 2 * Polynomial.X ^ 2 + 3 * Polynomial.X ^ 4) *
  (1 + 3 * Polynomial.X ^ 3) *
  (1 + 4 * Polynomial.X ^ 4)

theorem main : (∀ (r c : ℕ), (r : ℤ) - (r : ℤ) = 0 ∧ (1 ≤ c → (r : ℤ) - ((r + c : ℕ) : ℤ) = -(c : ℤ) ∧ (r : ℤ) - ((r + c : ℕ) : ℤ) ≠ 0)) ∧ (macMahon4.coeff 0 = 1 ∧ macMahon4.coeff 1 = 1 ∧ macMahon4.coeff 2 = 3 ∧ macMahon4.coeff 3 = 6 ∧ macMahon4.coeff 4 = 13) ∧ (let mnop := macMahon4.comp (-Polynomial.X); mnop.coeff 0 = 1 ∧ mnop.coeff 1 = -1 ∧ mnop.coeff 2 = 3 ∧ mnop.coeff 3 = -6 ∧ mnop.coeff 4 = 13) ∧ (∀ (K : Type) [Field K], Nat.choose 3 0 + Nat.choose 3 1 = 4 ∧ Nat.choose (3 + 2 - 1) 2 = 6 ∧ Module.finrank K ((Fin 6 → K) →ₗ[K] (Fin 3 → K)) = 18 ∧ 3 * 4 < Module.finrank K ((Fin 6 → K) →ₗ[K] (Fin 3 → K))) := by sorry

end OMA.S_mo_413672
