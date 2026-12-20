import Mathlib.Init
/-!
Counterexample for a general line bundle. Over the parameter line with
coordinate t, glue a rank two bundle E on ℙ¹ by transition
M=[[1,t z],[0,z²]], from the infinity frame to the finite frame.
Then X=ℙ(E) in the quotient convention is a smooth projective family
with connected fibers. Take L=O_{ℙ(E)}(1).

For t invertible (including over the generic field) the two polynomial
basis changes below turn M into z I, giving O(1)⊕O(1). Thus X_t is
ℙ¹×ℙ¹ and L_t is O(1,1), very ample by Segre. On standard affine charts
the Segre image is (u,v,uv); the equations below give the inverse.
At zero, the first projection glues to a trivial line quotient, hence
a section on which L restricts to O. In particular every positive power
has only constant restricted sections, as verified by matching Laurent
coefficients at the two ends. This rules out ampleness. No conclusion
about the special choice of the relative canonical bundle is intended.
-/

namespace OMA.S_mo_145851
open Lean.Grind
variable {K : Type} [Field K]

def M (t z : K) (p : K × K) := (p.1+t*z*p.2,z*z*p.2)
def finiteFrame (t z : K) (p : K × K) := (t*p.1,z*p.1+p.2)
def infinityFrame (t w : K) (p : K × K) := (-t*p.2,p.1+w*p.2)
def scale (z : K) (p : K × K) := (z*p.1,z*p.2)
def segre (u v : K) := (u,v,u*v)

theorem main : ∀ {K : Type} [Field K],
    (∀ t z w : K, z*w=1 →
      ∀ p, M t z (infinityFrame t w p) = scale z (finiteFrame t z p)) ∧
    (∀ t : K, t ≠ 0 → ∀ z w : K, ∃ A B : (K × K) → K × K, ∀ p,
      A (finiteFrame t z p)=p ∧ finiteFrame t z (A p)=p ∧
      B (infinityFrame t w p)=p ∧ infinityFrame t w (B p)=p) ∧
    (∀ u v r : K, (u,v,r) = segre u v ↔ r=u*v) ∧
    (∀ (z : K) (p : K × K), (M 0 z p).1=p.1) ∧
    (∀ a b : Int → K, (∀ i, i<0 → a i=0) → (∀ i, 0<i → b i=0) →
      (∀ i, a i=b i) → ∀ i, i ≠ 0 → a i=0 ∧ b i=0) := by
  sorry
end OMA.S_mo_145851
