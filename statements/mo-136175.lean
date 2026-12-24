import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.Ring

/-!
# A Bruhat counterexample to purity of tensor and internal Hom (MO 136175)

Use split flags (line ⊂ plane) in dimension three, over a finite field.
Take the two length-two Schubert surfaces S and T. The line lies in the
standard plane for S, and the plane contains the standard line for T.
Each is a projective line bundle over a projective line, so their ICs
are pure: A = K_S[2] and B = K_T[2], extended by zero. Here K is an
ℓ-adic coefficient field and q denotes the cardinality of the base field
in K. The affine chart at the standard flag has line (1,x,z), plane
normal (u,y,1); incidence is u + xy + z = 0. S has z = 0 and T has
u = 0. We check that the intersection C is the ordinary crossing xy = 0.

The tensor L = A ⊗ B = K_C[4]. For the crossing take the normalization
triangle K_C → K₁ ⊕ K₂ → K_e →, whose second arrow is difference of
restrictions to the intersection point e. The background cohomological
data below are the two long exact stalk sequences for that triangle
and its Verdier dual. Specifically:
* V = H⁻⁴(L)_e enters 0 → V → K² → K, with the difference map.
* W = H³(DL)_e = H⁻¹(D K_C)_e enters 0 → W → K → 0.
  Indeed D K_e = K_e, while D K_i = K_i(1)[2] for each smooth branch,
  which has zero cohomology in degrees -1 and 0. The outside zero maps
  below encode vanishing of their images. Maps are Frobenius equivariant.

Purity of weight w forces every eigenvalue q^m at stalk degree d
to satisfy 2m ≤ w+d, and the dual bound uses -w. Only these necessary
tests are used. We prove that the two exact sequences force failure
of the tests for every w, and also do so after dualizing the tensor
and twisting by (-2). The latter is precisely RHom(A,B) since
D B = B(2) and RHom(A,B) = D(A ⊗ D B).
-/

namespace OMA.S_mo_136175

def upper {K X : Type} [Field K] [AddCommGroup X] [Module K X]
    (q : K) (F : X →ₗ[K] X) (d w : ℤ) : Prop :=
  ∀ (m : ℤ) (x : X), x ≠ 0 → F x = q ^ m • x → 2 * m ≤ w + d

def purityTest {K X Y : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] (q : K) (F : X →ₗ[K] X) (G : Y →ₗ[K] Y)
    (d e w : ℤ) : Prop :=
  upper q F d w ∧ upper q G e (-w)

theorem main :
    (∀ (k : Type) [Field k] (x y : k),
      (∃ u z : k, u + x * y + z = 0 ∧ z = 0 ∧ u = 0) ↔ x = 0 ∨ y = 0) ∧
    (∀ (K V W : Type) [Field K] [AddCommGroup V] [Module K V]
      [AddCommGroup W] [Module K W] (q : K)
      (F : V →ₗ[K] V) (G : W →ₗ[K] W)
      (r : V →ₗ[K] K × K) (δ : W →ₗ[K] K),
      Function.Exact (0 : K →ₗ[K] V) r →
      Function.Exact r (fun t : K × K => t.1 - t.2) →
      Function.Exact (0 : K →ₗ[K] W) δ →
      Function.Exact δ (0 : K →ₗ[K] K) →
      (∀ v, r (F v) = r v) → (∀ u, δ (G u) = δ u) →
      (∀ w : ℤ, ¬ purityTest q F G (-4) 3 w) ∧
      (∀ w : ℤ, ¬ purityTest q ((q ^ (2 : ℤ)) • G) ((q ^ (-2 : ℤ)) • F) 3 (-4) w)) := by
  sorry

end OMA.S_mo_136175
