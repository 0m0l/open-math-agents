import Mathlib

namespace OMA.S_mo_251365
noncomputable section
open MvPolynomial
namespace MO251365

instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩

abbrev O := integralClosure ℤ (AlgebraicClosure ℚ)
abbrev F := RatFunc (AlgebraicClosure ℚ)
abbrev E := AlgebraicClosure F
abbrev Places := (p : Nat.Primes) → O →+* AlgebraicClosure (ZMod p.val)

-- Clear denominators in t and in the algebraic numbers before reduction.
def specialize {k : Type} [Field k] (r : O →+* k) : Polynomial O →+* RatFunc k :=
  Polynomial.eval₂RingHom (RatFunc.C.comp r) RatFunc.X

def generic := specialize O.val.toRingHom

variable {n m : ℕ}

def HasPoint {K : Type} [Field K] (f : Fin m → MvPolynomial (Fin n) K) : Prop :=
  ∃ x : Fin n → K, x ≠ 0 ∧ ∀ i, eval x (f i) = 0

-- Jacobian criterion on the punctured affine cone. At each geometric point
-- a subset of equations generates the localized ideal and has independent gradients.
def SmoothCone (f : Fin m → MvPolynomial (Fin n) E) : Prop :=
  ∀ x : Fin n → E, x ≠ 0 → (∀ i, eval x (f i) = 0) →
    ∃ s : Set (Fin m),
      LinearIndependent E (fun i : s => fun j => eval x (pderiv j (f i.val))) ∧
      ∀ i, ∃ g, eval x g ≠ 0 ∧ g * f i ∈ Ideal.span (f '' s)

-- Use generators of the homogeneous prime ideal of the projective variety.
def Variety (f : Fin m → MvPolynomial (Fin n) F) : Prop :=
  (Ideal.span (Set.range f)).IsPrime ∧
  HasPoint (fun i => map (algebraMap F E) (f i)) ∧
  SmoothCone (fun i => map (algebraMap F E) (f i))

end MO251365
end
open MO251365 MvPolynomial

theorem main : ∀ (r : Places) (n m : ℕ) (f : Fin m → MvPolynomial (Fin n) (Polynomial O)),
    (∀ i, ∃ d : ℕ, (f i).IsHomogeneous d) →
    Variety (fun i => map generic (f i)) →
    ((¬ HasPoint (fun i => map generic (f i))) ↔
    Set.Finite {p : Nat.Primes | HasPoint (fun i => map (specialize (r p)) (f i))}) := by sorry
end OMA.S_mo_251365
