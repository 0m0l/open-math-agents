import Mathlib

/-!
# Trace of Frobenius on the p-adic Tate module

Source https://mathoverflow.net/questions/336218, asked by Yang.
Credit @evnsnclr.

For every elliptic curve with good reduction over the Witt vectors of a finite
field, does every arithmetic Frobenius lift with cyclotomic character one
have p-adic Tate-module trace equal to one plus the size of the residue
field minus the number of points on the special fiber?

* The sentence defining K uses W(k)[1/p]. We use its fraction field, since
  W(k) is a discrete valuation ring with uniformizer p.
* The sentence specifying E over W(k) with good reduction is represented by
  a Weierstrass equation over W(k) with unit discriminant. The special fiber
  is obtained by taking the zeroth Witt coefficient. The point count in the
  definition of a_q includes the point at infinity, and subtraction is in ℤ.
* The sentence choosing a lift of the q-th power map is expressed by
  congruence modulo the radical of p in the integral closure of W(k).
  This radical is the maximal ideal of the extended valuation ring.
  The condition on the cyclotomic character means fixing all p-power
  roots of unity. Both conditions apply to the same automorphism.
* The question about the p-adic trace is written as its congruence modulo
  p^n for every positive n, with q given by the cardinality of k. At
  level n the action is on E[p^n], which is the quotient of the Tate
  module by p^n. Its matrix is computed in any additive identification
  with (ℤ/p^nℤ)^2. These identifications are automatically ℤ/p^nℤ-linear,
  and the congruences at all levels express equality in ℤ_p.

Numerical controls at p = q = 2 used y² + xy = x³ - 4x² - x. Enumerating its special
fiber gives four points and a_q = -1. Its discriminant is 289. The three
nonzero 2-torsion points have x-coordinates 0, 4, and -1/4 with y = -x/2.
Thus the level-one matrix for any Galois action is the identity, whose
trace is 0 modulo 2, while a_q is 1 modulo 2. The unramified tower and the
2-power cyclotomic tower are linearly disjoint over the base field in
this example, so arithmetic Frobenius lifts fixing the cyclotomic tower
exist.
-/

namespace OMA.S_mo_336218

abbrev WittFraction (p : ℕ) (k : Type*) [Field k] [Fact p.Prime] [CharP k p] :=
  FractionRing (WittVector p k)

/-- An arithmetic Frobenius lift acts as the q-th power on the residue field. -/
def IsArithmeticFrobenius {R L : Type*} [CommRing R] [Field L] [Algebra R L]
    (p q : ℕ) (σ : L → L) : Prop :=
  ∀ x : L, IsIntegral R x →
    ∃ m : ℕ, 0 < m ∧ ∃ y : L, IsIntegral R y ∧ (σ x - x ^ q) ^ m = (p : L) * y

/-- The kernel of the p-adic cyclotomic character fixes every p-power root of unity. -/
def FixesCyclotomicRoots {L : Type*} [Field L] (p : ℕ) (σ : L → L) : Prop :=
  ∀ (n : ℕ) (z : L), z ^ (p ^ n) = 1 → σ z = z

/-- The additive group of m-torsion points in an additive commutative group. -/
def torsionPoints (G : Type*) [AddCommGroup G] (m : ℕ) : AddSubgroup G where
  carrier := {P | m • P = 0}
  zero_mem' := nsmul_zero _
  add_mem' := by
    intro P Q hP hQ
    change m • P = 0 at hP
    change m • Q = 0 at hQ
    change m • (P + Q) = 0
    simp [hP, hQ]
  neg_mem' := by
    intro P hP
    change m • P = 0 at hP
    change m • (-P) = 0
    simp [hP]

/-- The action on torsion induced by an additive endomorphism. -/
def torsionAction {G : Type*} [AddCommGroup G] (m : ℕ) (f : G →+ G) :
    torsionPoints G m →+ torsionPoints G m where
  toFun P := ⟨f P, by
    change m • f P.val = 0
    rw [← map_nsmul, show m • P.val = 0 from P.property, map_zero]⟩
  map_zero' := Subtype.ext (map_zero f)
  map_add' P Q := Subtype.ext (map_add f P.val Q.val)

/-- The trace modulo m of the action on m-torsion in the given coordinates. -/
def torsionTrace {G : Type*} [AddCommGroup G] (m : ℕ) (f : G →+ G)
    (b : (Fin 2 → ZMod m) ≃+ torsionPoints G m) : ZMod m :=
  Matrix.trace (fun i j => b.symm (torsionAction m f (b (Pi.single j 1))) i)

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [Finite k] [CharP k p]
      (E : WeierstrassCurve (WittVector p k)) [E.IsElliptic]
      (σ : AlgebraicClosure (WittFraction p k) ≃ₐ[WittFraction p k]
        AlgebraicClosure (WittFraction p k)),
      IsArithmeticFrobenius (R := WittVector p k) p (Nat.card k) σ →
      FixesCyclotomicRoots p σ →
      letI : DecidableEq (AlgebraicClosure (WittFraction p k)) := Classical.decEq _
      ∀ (n : ℕ), 0 < n →
      ∀ b : (Fin 2 → ZMod (p ^ n)) ≃+
        torsionPoints (E.baseChange (AlgebraicClosure (WittFraction p k))).toAffine.Point
          (p ^ n),
        torsionTrace (p ^ n)
          (WeierstrassCurve.Affine.Point.map (W' := E.toAffine) σ.toAlgHom) b =
          ((1 + (Nat.card k : ℤ) -
            (Nat.card (E.map (WittVector.constantCoeff (p := p) (R := k))).toAffine.Point : ℤ) : ℤ) :
              ZMod (p ^ n)) := by
  sorry

end OMA.S_mo_336218
