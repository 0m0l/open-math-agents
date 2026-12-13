import Mathlib

namespace OMA.S_mo_95105

open Filter Topology

/-- https://mathoverflow.net/questions/95105 asks for an explicit nonconstant invariant
in the x-adic completion of the perfect polynomial ring over the field of q elements.
Take R to be that completed ring with its multiplicative x-adic norm, q=m+2, and
b i the q^(i+1)-th root of x. We use only completeness, the ultrametric inequality,
additivity of the q-th power and the indicated norm and root identities. A unit
substitution has coefficients a in the finite field, with a unit constant term, and
acts on each b i by the indicated convergent additive power series. The polynomials
d start at zero and are iterated simultaneously. Their zeroth coordinate gives
successive explicit approximations to the invariant. Its norm distinguishes it
from every constant. The last clause identifies the value with the Lubin–Tate
parameter for any compatible torsion tower within the stated radius of these roots.
There was no posted answer on MathOverflow; Dror suggested a recursive expansion
in the comments.
Credit: @mjkang-estrella -/
def update {R : Type} [CommRing R] (m : ℕ) (b d : ℕ → R) (i : ℕ) : R :=
  d (i+1)^(m+2) - (b 0+d 0)^(m+1)*(b (i+1)+d (i+1))

def correction {R : Type} [CommRing R] (m : ℕ) (b : ℕ → R) : ℕ → ℕ → R
  | 0 => fun _ => 0
  | n+1 => update m b (correction m b n)

def approx {R : Type} [CommRing R] (m : ℕ) (b : ℕ → R) (n : ℕ) : R :=
  -(b 0+correction m b n 0)^(m+1)

theorem main : ∀ (R : Type) [NormedCommRing R] [NormMulClass R] [NormOneClass R]
    [CompleteSpace R] [IsUltrametricDist R] (m : ℕ) (b : ℕ → R),
    (∀ u v : R, (u+v)^(m+2)=u^(m+2)+v^(m+2)) →
    (∀ i, b (i+1)^(m+2)=b i) → 0<‖b 0‖ → (∀ i, ‖b i‖<1) →
    ∃ y : R, Tendsto (approx m b) atTop (𝓝 y) ∧ ‖y‖=‖b 0‖^(m+1) ∧
      (∀ (s : R ≃+* R), (∀ v, ‖s v‖=‖v‖) → ∀ a : ℕ → R,
        (∀ k, (a k)^(m+2)=a k) → (a 0)^(m+1)=1 → (∀ k, ‖a k‖≤1) →
        (∀ i, HasSum (fun k => a k*(b i)^((m+2)^k)) (s (b i))) → s y=y) ∧
      (∀ (v : ℕ → R) (z : R), z= -(v 0)^(m+1) →
        (∀ i, v i=v (i+1)^(m+2)+z*v (i+1)) →
        (∀ i, ‖v i-b i‖≤‖b 0‖^(m+1)) → z=y) := by
  sorry

end OMA.S_mo_95105
