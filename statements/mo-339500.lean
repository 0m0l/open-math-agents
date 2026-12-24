import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Source: https://mathoverflow.net/questions/339500
Credit: @Kay0k1

Surface cones at an isolated fixed point. Compute the local factor by
summing inverse tangent Euler classes on a regular toric subdivision.
Rays are primitive lattice vectors in fan order; adjacent determinants
are one. At a generic equivariant parameter t the two dual basis weights
for a smooth chart (a,b) are det(t,b) and det(a,t).

For any such chain the sum is det(a,b) divided by the product of the
two endpoint linear forms, independently of the resolution. Thus the
singular numerator is the lattice index, not necessarily one. We prove
the subdivision calculation over any characteristic zero field, not
the geometric pushforward theorem, existence of resolutions, or a
formula for twisted families over positive-dimensional fixed loci.
-/

namespace OMA.S_mo_339500

abbrev Ray := ℤ × ℤ

def det (a b : Ray) := a.1 * b.2 - a.2 * b.1

variable {K : Type} [Field K]

def w (t : K × K) (a : Ray) : K := (a.1 : K) * t.2 - (a.2 : K) * t.1

inductive Charts (t : K × K) : Ray → Ray → K → Prop
  | one (a b : Ray) (h : det a b = 1) (ha : w t a ≠ 0) (hb : w t b ≠ 0) :
      Charts t a b (1 / (w t a * -w t b))
  | glue {a b c : Ray} {x y : K} :
      Charts t a b x → Charts t b c y → Charts t a c (x + y)

theorem main :
    ∀ (K : Type) [Field K] [CharZero K] (t : K × K) (a b : Ray) (x : K),
      Charts t a b x → w t a ≠ 0 ∧ w t b ≠ 0 ∧
        x = (det a b : K) / (w t a * -w t b) := by
  sorry

end OMA.S_mo_339500
