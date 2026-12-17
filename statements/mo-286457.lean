import Mathlib

/-!
https://mathoverflow.net/questions/286457 asks how to recover the
ternary ideal norm form from the two integral matrices in Bhargava's
cubic-order correspondence.

For the row ideal I, the answer is the determinant with columns
x, −adj(Aᵀ) Bᵀ x, and −adj(Bᵀ) Aᵀ x. It uses only A, B, and x.
Transposing both matrices gives the form for the other ideal.

The theorem verifies the formula in the normal basis (1, ω, θ) of a
cubic order. The columns of P and Q give oriented bases of the two
balanced ideals, so their determinants multiply to one. The matrices
S and T extract the θ and ω coefficients of a product in the order
basis, and their transforms by P and Q give A and B. The determinant
equals the norm of the element with ideal coordinates x divided by
the oriented ideal norm det P. The algebra over ℚ can be any
commutative algebra with this basis and multiplication table. This
includes cubic fields and both kinds of reducible étale cubic algebra
in Bhargava's correspondence.

Bhargava's Higher Composition Laws II, Theorem 2 and equation (11),
give the balanced-ideal correspondence and the multiplication
matrices from which the determinant follows. The MathOverflow
question had no posted answer when checked.

Credit: @mjkang-estrella
-/

namespace OMA.S_mo_286457

abbrev M (R : Type*) := Matrix (Fin 3) (Fin 3) R

def S (a c : ℚ) : M ℚ := !![0,0,1; 0,-a,0; 1,0,-c]
def T (b d : ℚ) : M ℚ := !![0,1,0; 1,b,0; 0,0,d]

def omega (a b c d : ℚ) : M ℚ := !![0,-(a*c),-(a*d); 1,b,0; 0,-a,0]
def theta (a b c d : ℚ) : M ℚ := !![0,-(a*d),-(b*d); 0,0,d; 1,0,-c]

def cols {R : Type*} (x y z : Fin 3 → R) : M R :=
  Matrix.of fun i j => ![x i, y i, z i] j

def rowForm {R : Type*} [CommRing R] (A B : M R) (x : Fin 3 → R) : R :=
  (cols x ((-(A.transpose.adjugate * B.transpose)).mulVec x)
    ((-(B.transpose.adjugate * A.transpose)).mulVec x)).det

theorem main : ∀ (K : Type*) [CommRing K] [Algebra ℚ K] (e : Module.Basis (Fin 3) ℚ K)
    (a b c d : ℚ) (P Q : M ℚ) (A B : M ℤ), e 0 = 1 →
    Algebra.leftMulMatrix e (e 1) = omega a b c d →
    Algebra.leftMulMatrix e (e 2) = theta a b c d →
    P.det * Q.det = 1 →
    A.map (Int.castRingHom ℚ) = P.transpose * S a c * Q →
    B.map (Int.castRingHom ℚ) = P.transpose * T b d * Q →
    ∀ x : Fin 3 → ℤ, ((rowForm A B x : ℤ) : ℚ) =
      Algebra.norm ℚ (e.equivFun.symm (P.mulVec fun i => (x i : ℚ))) / P.det := by
  sorry

end OMA.S_mo_286457
