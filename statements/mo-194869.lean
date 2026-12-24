import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Maps.Proper.Basic

/-!
# When is a smooth function locally equivalent to a Taylor truncation?

Source: https://mathoverflow.net/questions/194869
Credit: question by Lisa, solution by @siddsg7.

The question asks for sufficient assumptions. Here is a geometric test using
growth on rays. On the whole Euclidean space, assume that f is proper and
strictly increasing outwards from a center a. At each p ask that some Taylor
truncation be proper with the same strict growth about a possibly different
center b. Require that p is a center for both or for neither. Then one can
take both neighborhoods to be the whole spaces, even requiring that the
source homeomorphism fix p. This allows degenerate minima. For instance,
f(x) = exp(‖x‖⁴) works in every dimension. At zero use the quartic jet
1 + ‖x‖⁴. Elsewhere the gradient is nonzero and the Hessian is positive
definite (it contains 4‖x‖²f(x) times the identity plus a positive
semidefinite term). Thus the quadratic jet grows on rays from its unique
minimum, which differs from p. This example illustrates the test.

We also give the local version on arbitrary open U. Take a proper radial-growth
extension F of the germ of f and a proper radial-growth Taylor truncation T.
After subtracting their minima and rescaling the second height by c > 0 so
that the heights match at p, ask for a common open band around that height
whose two inverse images coincide, lie in U, and have F = f there.
This boundary condition ensures *the same* neighborhood on both sides.
No analyticity, nondegeneracy, or finite Jacobian codimension is used.
The finite determinacy criteria discussed in the comments concern germs.
-/

namespace OMA.S_mo_194869
open Set
open scoped ContDiff
noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ}

/-- The total-degree Taylor truncation in diagonal multilinear notation. -/
def jet (f : E n → ℝ) (p : E n) (k : ℕ) (x : E n) : ℝ :=
  ∑ i ∈ Finset.range (k+1), iteratedFDeriv ℝ i f p (fun _ => x-p) / (i.factorial : ℝ)

def Growth (f : E n → ℝ) (a : E n) : Prop :=
  IsProperMap f ∧ ∀ v : E n, v ≠ 0 → StrictMonoOn (fun t : ℝ => f (a + t • v)) (Ici 0)

def Fits (U : Set (E n)) (f : E n → ℝ) (p : E n) (T : E n → ℝ) : Prop :=
  ∃ (F : E n → ℝ) (a b : E n) (c : ℝ) (S : Set ℝ),
    Growth F a ∧ Growth T b ∧ 0 < c ∧ F p - F a = c * (T p - T b) ∧
    IsOpen S ∧ F p - F a ∈ S ∧
    (∀ x, F x - F a ∈ S ↔ c * (T x - T b) ∈ S) ∧
    (∀ x, F x - F a ∈ S → x ∈ U ∧ F x = f x)

def Claim : Prop :=
  (∀ (d : ℕ) (f : E d → ℝ) (a : E d), ContDiff ℝ ∞ f → Growth f a →
    (∀ p, ∃ k b, Growth (jet f p k) b ∧ (p = a ↔ p = b)) →
    ∀ p, ∃ (k : ℕ) (φ : E d ≃ₜ E d) (ψ : ℝ ≃ₜ ℝ),
      φ p = p ∧ ∀ x, f x = ψ (jet f p k (φ x))) ∧
  ∀ (d : ℕ) (U : Set (E d)) (f : E d → ℝ),
    IsOpen U → ContDiffOn ℝ ∞ f U → IsProperMap (U.domRestrict f) →
    (∀ p ∈ U, ∃ k, Fits U f p (jet f p k)) →
    ∀ p ∈ U, ∃ (k : ℕ) (V : Set (E d)) (_ : IsOpen V) (hp : p ∈ V) (_ : V ⊆ U)
      (φ : V ≃ₜ V) (ψ : ℝ ≃ₜ ℝ),
      φ ⟨p, hp⟩ = ⟨p, hp⟩ ∧ ∀ x : V, f x = ψ (jet f p k (φ x))

end
theorem main : Claim := by
  sorry
end OMA.S_mo_194869
