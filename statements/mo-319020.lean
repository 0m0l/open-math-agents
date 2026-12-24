import Mathlib

/-!
# Computing higher structure-sheaf cohomology under a sum-of-degrees bound

Source: https://mathoverflow.net/questions/319020 (pi_1)
Credit: @Cameron-Lyons (Codex)

We use two standard coordinate descriptions of projective cohomology.
The first is the Koszul direct limit, with a graded free resolution.
The second is the affine Čech complex with denominators cleared.

UNIFORM COMPUTATION. Let S=k[X₁,...,Xₘ]. For a closed algebraic subset
use the radical homogeneous ideal and write R for the coordinate ring.
In positive degree i, the group to compute is H^{i+1}_{S₊}(R) in degree
zero. The Koszul complexes on X₁^e,...,Xₘ^e, by self-duality, give the
direct limit of Tor^S_{m-1-i}(R,S/(X₁^e,...,Xₘ^e)) in degree me. The
transition to e+r multiplies by the r-th power of the product of all
variables. This follows by taking the tensor product of the one-variable
two-term complexes, whose dual transition is multiplication in degree one
and the identity in degree zero.

Compute Tor using a homogeneous free resolution of R. In the three terms
around homological degree m-1-i take the incoming matrix B, the outgoing
matrix L, and the lists of generator degrees b,w in the source and target
of B. A vector in box w at e consists of polynomials of degrees me-wᵢ.
Discard monomials having some exponent ≥ e. This is reduction modulo
trunc. Cycles are given by negligible (L p), boundaries by negligible
(p - B v). The theorem proves a single finite cutoff for the direct
limit. It proves preservation and descent of cycles and both directions
of the boundary criterion, even for arbitrary polynomial matrices. Thus
the answer is finite linear algebra as soon as all bᵢ,wᵢ < e+m. The
degree-sum restriction is unnecessary for this computation.

EXAMPLE. The numerical assumption does not force vanishing. In complex
P^36 take 34 coordinates x,y,z,w,T₁,...,T₃₀ and three more u₀,u₁,u₂.
Put f=(x^6,y^6,x z^5 - y w^5). The five equations are the coefficients
of the product of two quadratics with coefficient lists u and u^6+f.
They have degree seven, with 35 < 36. Use the reduced zero set.

Projection forgetting u is finite onto P^33. The two components of the
union in the sense of its two defining pieces have u=0 or u^6+f=0.
The second algebra is free over A on the u monomials indexed by Powers
(each exponent < 6), by monic division. Over the fraction field it is
reduced in characteristic zero by separability. Freeness then gives
reducedness over A. The intersection has algebra A/J. Thus the coordinate
module of the reduced union consists of pairs (a,b) with a-b₀ in J,
by the fiber product exact sequence. This is the model Parts, regular.
For the degrees used below the shifted degrees are all nonnegative.

On the coordinate cover of P^33 and its finite inverse image the ordinary
Čech term for q-fold intersections has cohomological degree q-1. Use
denominator (∏ Xᵢ)^e on each intersection. The alternating differential
on numerators is diff and an increase in denominator power is step.
The witness at q=31 is a cycle never becoming a boundary, even after
arbitrary denominator increases. Hence H^30 of this reduced X is nonzero.
The three-generator construction is inspired by Caviglia's regularity
example. The two formal conclusions concern polynomial modules over any
field. The reduced geometric example uses characteristic zero.
-/

namespace OMA.S_mo_319020
open MvPolynomial
noncomputable section
variable {k : Type} [Field k]

section uniform
variable {m : ℕ}

abbrev Pol (k : Type) [Field k] (m : ℕ) := MvPolynomial (Fin m) k

def trunc (k : Type) [Field k] (m e : ℕ) : Ideal (Pol k m) :=
  Ideal.span ((fun s => monomial s 1) '' Set.range (fun i => Finsupp.single i e))

def diag (k : Type) [Field k] (m r : ℕ) : Pol k m := (∏ i, X i) ^ r

def box (k : Type) [Field k] {I : Type} (m : ℕ) (a : I → ℕ) (e : ℕ) :
    Submodule k (I → Pol k m) :=
  Submodule.pi Set.univ (fun i => homogeneousSubmodule (Fin m) k (m*e-a i))

def liftVec {I : Type} (r : ℕ) (p : I → Pol k m) : I → Pol k m :=
  fun i => diag k m r * p i

def negligible {I : Type} (e : ℕ) (p : I → Pol k m) : Prop :=
  ∀ i, p i ∈ trunc k m e

def applyMat {I O : Type} [Fintype I] (B : O → I → Pol k m)
    (p : I → Pol k m) : O → Pol k m :=
  fun j => ∑ i, B j i * p i

end uniform

abbrev A (k : Type) [Field k] := MvPolynomial (Fin 34) k
abbrev Face (q : ℕ) := Fin q ↪o Fin 34
variable {q : ℕ}

def del (I : Face (q+1)) (j : Fin (q+1)) : Face q :=
  (Fin.succAboveOrderEmb j).trans I

def D (e : ℕ) (p : Face q → A k) (I : Face (q+1)) : A k :=
  ∑ j, (-1 : A k)^j.val * X (I j)^e * p (del I j)

def advance (r : ℕ) (p : Face q → A k) (I : Face q) : A k :=
  (∏ j, X (I j)) ^ r * p I

def J (k : Type) [Field k] : Ideal (A k) :=
  Ideal.span {X 0 ^ 6, X 1 ^ 6, X 0 * X 2 ^ 5 - X 1 * X 3 ^ 5}

def cochain (e : ℕ) (p : Face q → A k) : Prop :=
  ∀ I, p I ∈ J k ∧ (p I).IsHomogeneous (q*e)

def pack (u : Fin 3 → k) : Polynomial k :=
  Polynomial.C (u 0) + Polynomial.C (u 1) * Polynomial.X +
    Polynomial.C (u 2) * Polynomial.X^2

def aux (a : Fin 34 → k) (u : Fin 3 → k) : Fin 3 → k :=
  ![u 0 ^ 6 + a 0 ^ 6, u 1 ^ 6 + a 1 ^ 6,
    u 2 ^ 6 + (a 0 * a 2 ^ 5 - a 1 * a 3 ^ 5)]

def equations (a : Fin 34 → k) (u : Fin 3 → k) (i : Fin 5) : k :=
  (pack u * pack (aux a u)).coeff i.val

abbrev Powers := Fin 3 → Fin 6
abbrev Parts (k : Type) [Field k] (q : ℕ) :=
  (Face q → A k) × (Powers → Face q → A k)

def regular (e : ℕ) (p : Parts k q) : Prop :=
  (∀ I, (p.1 I).IsHomogeneous (q*e)) ∧
  (∀ (v : Powers) I, (p.2 v I).IsHomogeneous (q*e-∑ i, (v i).val)) ∧
  ∀ I, p.1 I - p.2 0 I ∈ J k

def diff (e : ℕ) (p : Parts k q) : Parts k (q+1) :=
  (D e p.1, fun v => D e (p.2 v))

def step (r : ℕ) (p : Parts k q) : Parts k q :=
  (advance r p.1, fun v => advance r (p.2 v))

theorem main :
    (∀ (k : Type) [Field k] (m : ℕ) (I I' O : Type) [Fintype I] [Fintype I']
      [Fintype O] (L : O → I → Pol k m) (B : I → I' → Pol k m)
      (w : I → ℕ) (b : I' → ℕ) (e : ℕ),
      0 < m → 0 < e → (∀ i, w i < e+m) → (∀ j, b j < e+m) →
      (box k m w e).FG ∧ (box k m b e).FG ∧ ∀ r : ℕ,
      (∀ v ∈ box k m w e, liftVec r v ∈ box k m w (e+r) ∧
        (negligible (e+r) (applyMat L (liftVec r v)) ↔ negligible e (applyMat L v))) ∧
      (∀ p ∈ box k m w (e+r), negligible (e+r) (applyMat L p) →
        ∃ v ∈ box k m w e, negligible e (applyMat L v) ∧ negligible (e+r) (p - liftVec r v)) ∧
      (∀ p : I → Pol k m,
        (∃ v ∈ box k m b (e+r), negligible (e+r) (liftVec r p - applyMat B v)) ↔
        ∃ v ∈ box k m b e, negligible e (p - applyMat B v))) ∧
    (∀ (k : Type) [Field k] (a : Fin 34 → k) (u : Fin 3 → k),
      (∀ i : Fin 5, equations a u i = 0) ↔ u = 0 ∨ aux a u = 0) ∧
    (∀ (k : Type) [Field k], ∃ p : Parts k 31, regular 25 p ∧ diff 25 p = 0 ∧
      ∀ r : ℕ, regular (25+r) (step r p) ∧
        ∀ v : Parts k 30, regular (25+r) v → diff (25+r) v ≠ step r p) := by
  sorry

end
end OMA.S_mo_319020
