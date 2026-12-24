import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.End
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range

/-!
Source: https://mathoverflow.net/questions/167582
Credit: @Kay0k1

An obstruction to nondegeneration examples over fields of cohomological
dimension at most two. Use a first quadrant cohomological spectral sequence.
Page index r denotes E_(r+2); write each possible differential with
source (p,q+r+1) and target (p+r+2,q). In this width the image of the
restriction edge in degree q+1 is the kernel of d2 from column zero;
we take this usual convergence identification as input.

Degeneration is equivalent to surjectivity of all these restriction maps.
If the base edge in degree two has a retraction (for example from a
rational point), any failure must come from geometric degree at least
two. For an equivariant endomorphism with a split annihilating polynomial
on the source, a failure forces a root of this polynomial to occur as
an eigenvalue in the target, even with nonsemisimple action. Thus a
two-row example with such a section is impossible.

This is a spectral sequence criterion, not a construction of continuous
etale cohomology or of a nonproper variety realizing nondegeneration.
-/

namespace OMA.S_mo_167582

def factors {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (T : Module.End K V) : List K → V → V
  | [], x => x
  | a :: as, x => factors T as (T x - a • x)

structure Page (K : Type) [Field K] where
  E : ℕ → ℕ → ℕ → Type
  [add : ∀ r p q, AddCommGroup (E r p q)]
  [modE : ∀ r p q, Module K (E r p q)]
  d : ∀ r p q, E r p (q+r+1) →ₗ[K] E r (p+r+2) q
  width : ∀ r p q, 2 < p → Subsingleton (E r p q)

namespace Page
variable {K : Type} [Field K] (P : Page K)

instance (r p q : ℕ) : AddCommGroup (P.E r p q) := P.add r p q
instance (r p q : ℕ) : Module K (P.E r p q) := P.modE r p q

def Degenerate : Prop := ∀ r p q, P.d r p q = 0

end Page

theorem main :
    ∀ (K : Type) [Field K] (P : Page K)
      (H : ℕ → Type) [∀ q, AddCommGroup (H q)] [∀ q, Module K (H q)]
      (res : ∀ q, H (q+1) →ₗ[K] P.E 0 0 (q+1)),
      (∀ q, LinearMap.range (res q) = LinearMap.ker (P.d 0 0 q)) →
      (P.Degenerate ↔ ∀ q, Function.Surjective (res q)) ∧
      ∀ (base : P.E 0 2 0 →ₗ[K] H 2) (sec : H 2 →ₗ[K] P.E 0 2 0),
        Function.LeftInverse sec base → (∀ x, base (P.d 0 0 0 x) = 0) →
        ∀ (S : ∀ q, Module.End K (P.E 0 0 (q+1)))
          (T : ∀ q, Module.End K (P.E 0 2 q)) (roots : ℕ → List K),
          (∀ q x, P.d 0 0 q (S q x) = T q (P.d 0 0 q x)) →
          (∀ q x, factors (S q) (roots q) x = 0) →
          ¬ P.Degenerate →
          ∃ q, 0 < q ∧ ¬ Function.Surjective (res q) ∧
            ∃ a ∈ roots q, ∃ y, y ≠ 0 ∧ T q y = a • y := by
  sorry

end OMA.S_mo_167582
