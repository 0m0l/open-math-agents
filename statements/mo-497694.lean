import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.FieldTheory.IsAlgClosed.Basic

namespace OMA.S_mo_497694

/-- Nonzero vectors in k^3 representing homogeneous coordinates on P^2_k. -/
abbrev P2Vec (k : Type*) [Field k] : Type _ :=
  { v : Fin 3 → k // v ≠ 0 }

/-- Projective equivalence of nonzero vectors in k^3. -/
def P2Rel {k : Type*} [Field k] (u v : P2Vec k) : Prop :=
  ∃ c : k, c ≠ 0 ∧ ∀ i : Fin 3, v.1 i = c * u.1 i

/-- Setoid structure on nonzero vectors in k^3 defining P^2_k. -/
def P2Setoid (k : Type*) [Field k] : Setoid (P2Vec k) where
  r := P2Rel
  iseqv := {
    refl := fun u => ⟨1, one_ne_zero, fun i => (one_mul (u.1 i)).symm⟩
    symm := fun {u v} ⟨c, hc, h⟩ =>
      ⟨c⁻¹, inv_ne_zero hc, fun i => by rw [h i, inv_mul_cancel_left₀ hc]⟩
    trans := fun {u v w} ⟨c₁, hc₁, h₁⟩ ⟨c₂, hc₂, h₂⟩ =>
      ⟨c₂ * c₁, mul_ne_zero hc₂ hc₁, fun i => by rw [h₂ i, h₁ i, mul_assoc]⟩
  }

/-- The projective plane P^2 over a field k. -/
def P2 (k : Type*) [Field k] : Type _ :=
  Quotient (P2Setoid k)

/-- Constructor for a point [v] in P^2_k from a nonzero vector v in k^3. -/
def mkP2 {k : Type*} [Field k] (v : Fin 3 → k) (hv : v ≠ 0) : P2 k :=
  Quotient.mk (P2Setoid k) ⟨v, hv⟩

/-- Vanishing of a polynomial at a projective point p in P^2_k. -/
def VanishesAt {k : Type*} [Field k] (f : MvPolynomial (Fin 3) k) (p : P2 k) : Prop :=
  ∀ v : P2Vec k, Quotient.mk (P2Setoid k) v = p → MvPolynomial.eval v.1 f = 0

/-- A subset of P^2_k is Zariski-closed if it is the common zero locus of a set
of homogeneous polynomials in k[X_0, X_1, X_2]. -/
def IsZariskiClosed {k : Type*} [Field k] (Z : Set (P2 k)) : Prop :=
  ∃ S : Set (MvPolynomial (Fin 3) k),
    (∀ f ∈ S, ∃ d : ℕ, f.IsHomogeneous d) ∧
    Z = { p : P2 k | ∀ f ∈ S, VanishesAt f p }

/-- A subset of P^2_k is Zariski-open if its complement is Zariski-closed. -/
def IsZariskiOpen {k : Type*} [Field k] (U : Set (P2 k)) : Prop :=
  IsZariskiClosed Uᶜ

/-- A regular morphism between subsets U, V of P^2_k: locally around every point
p in U, it is given on a Zariski-open neighborhood W ⊆ U of p by three
homogeneous polynomials of the same degree with no common zero on W. -/
def IsRegularMorphism {k : Type*} [Field k] (U V : Set (P2 k)) (φ : U → V) : Prop :=
  ∀ p : U, ∃ (W : Set (P2 k)) (hW : W ⊆ U) (d : ℕ) (f : Fin 3 → MvPolynomial (Fin 3) k),
    IsZariskiOpen W ∧ p.1 ∈ W ∧
    (∀ i : Fin 3, (f i).IsHomogeneous d) ∧
    ∀ (q : P2 k) (hq : q ∈ W) (v : P2Vec k),
      Quotient.mk (P2Setoid k) v = q →
      ∃ hne : (fun i => MvPolynomial.eval v.1 (f i)) ≠ 0,
        (φ ⟨q, hW hq⟩).1 = mkP2 (fun i => MvPolynomial.eval v.1 (f i)) hne

/-- Two quasi-projective subsets U, V of P^2_k are isomorphic if there exist
mutually inverse regular morphisms between them. -/
def AreIsomorphic {k : Type*} [Field k] (U V : Set (P2 k)) : Prop :=
  ∃ (φ : U → V) (ψ : V → U),
    IsRegularMorphism U V φ ∧ IsRegularMorphism V U ψ ∧
    (∀ x : U, ψ (φ x) = x) ∧ (∀ y : V, φ (ψ y) = y)

/-- The point [1 : 0 : 0] in P^2_k. -/
def pt100 (k : Type*) [Field k] : P2 k :=
  mkP2 ![1, 0, 0] (fun h => one_ne_zero (congrFun h 0))

/-- The point [0 : 1 : 0] in P^2_k. -/
def pt010 (k : Type*) [Field k] : P2 k :=
  mkP2 ![0, 1, 0] (fun h => one_ne_zero (congrFun h 1))

/-- The point [1 : 1 : 0] in P^2_k. -/
def pt110 (k : Type*) [Field k] : P2 k :=
  mkP2 ![1, 1, 0] (fun h => one_ne_zero (congrFun h 0))

/-- The point [0 : 0 : 1] in P^2_k. -/
def pt001 (k : Type*) [Field k] : P2 k :=
  mkP2 ![0, 0, 1] (fun h => one_ne_zero (congrFun h 2))

/-- X = P^2_k minus three collinear points [1:0:0], [0:1:0], [1:1:0]. -/
def X_collinear (k : Type*) [Field k] : Set (P2 k) :=
  ({pt100 k, pt010 k, pt110 k} : Set (P2 k))ᶜ

/-- Y = P^2_k minus three non-collinear points [1:0:0], [0:1:0], [0:0:1]. -/
def Y_noncollinear (k : Type*) [Field k] : Set (P2 k) :=
  ({pt100 k, pt010 k, pt001 k} : Set (P2 k))ᶜ

/-- The common open subset U = P^2_k minus all four points. -/
def U_common (k : Type*) [Field k] : Set (P2 k) :=
  ({pt100 k, pt010 k, pt110 k, pt001 k} : Set (P2 k))ᶜ

/-- Answer to MO 497694 (No): Over any algebraically closed field k, the two
smooth irreducible quasi-projective surfaces X = P^2_k \ {[1:0:0], [0:1:0], [1:1:0]}
and Y = P^2_k \ {[1:0:0], [0:1:0], [0:0:1]} contain the isomorphic (in fact
identical) Zariski-open subset U = P^2_k \ {[1:0:0], [0:1:0], [1:1:0], [0:0:1]}
whose complements X \ U = {[0:0:1]} and Y \ U = {[1:1:0]} are single closed
points (hence isomorphic and of codimension 2 >= 2), yet X and Y are NOT
isomorphic as algebraic varieties. -/
theorem main : ∀ (k : Type) [Field k] [IsAlgClosed k],
    IsZariskiOpen (X_collinear k) ∧
    IsZariskiOpen (Y_noncollinear k) ∧
    IsZariskiOpen (U_common k) ∧
    U_common k ⊆ X_collinear k ∧
    U_common k ⊆ Y_noncollinear k ∧
    X_collinear k \ U_common k = {pt001 k} ∧
    Y_noncollinear k \ U_common k = {pt110 k} ∧
    AreIsomorphic (U_common k) (U_common k) ∧
    ¬ AreIsomorphic (X_collinear k) (Y_noncollinear k) := by
  sorry

end OMA.S_mo_497694
