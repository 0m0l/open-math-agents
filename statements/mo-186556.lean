import Mathlib.RingTheory.Ideal.Operations
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# MO 186556. A dilation criterion for the tangent cone

https://mathoverflow.net/questions/186556

Here is a sufficient condition, giving even pointed Zariski-local isomorphism.
Take a pointed affine open Spec A at a rational point with ideal m. Suppose the
m-adic filtration is separated and there is a locally diagonalizable dilation
with eigenvalues among the distinct nonnegative powers of q. Only its effect
on functions modulo m and on m/m² is prescribed. In particular the weights
are not assumed to agree with orders of vanishing.

We prove the pointed coordinate algebra isomorphism with the tangent cone.
The presentation below spells out the definition of its coordinate algebra:
the direct sum of m^i/m^(i+1), with multiplication on representatives and
augmentation at the vertex. Symbol maps are written with arbitrary linear
extensions off m^i (over a field), whose values there do not matter.
-/
namespace OMA.S_mo_186556

variable {K A G : Type} [Field K] [CommRing A] [Algebra K A] [CommRing G] [Algebra K G]

structure Dilation (m : Ideal A) (q : K) where
  d : A →ₐ[K] A
  distinct : Function.Injective (fun n : ℕ => q^n)
  fixed : ∀ x, d x - x ∈ m
  tangent : ∀ x ∈ m, d x - q • x ∈ m^2
  parts : A →ₗ[K] (ℕ →₀ A)
  expand : ∀ x, ∑ i ∈ (parts x).support, parts x i = x
  eigen : ∀ x i, d (parts x i) = q^i • parts x i
  purePart : ∀ i x, d x = q^i • x → parts x = Finsupp.single i x

structure ConeRing (m : Ideal A) (a : A →ₐ[K] K) (b : G →ₐ[K] K) where
  s : ℕ → A →ₗ[K] G
  ker : ∀ i x, x ∈ m^i → (s i x = 0 ↔ x ∈ m^(i+1))
  unit : s 0 1 = 1
  product : ∀ i j x y, x ∈ m^i → y ∈ m^j → s (i+j) (x*y) = s i x * s j y
  direct : ∀ (t : Finset ℕ) (v : ℕ → A), (∀ i ∈ t, v i ∈ m^i) →
    (∑ i ∈ t, s i (v i)) = 0 → ∀ i ∈ t, s i (v i) = 0
  span : ∀ g : G, ∃ (t : Finset ℕ) (v : ℕ → A),
    (∀ i ∈ t, v i ∈ m^i) ∧ ∑ i ∈ t, s i (v i) = g
  vertex : ∀ x, b (s 0 x) = a x
  positive : ∀ i x, x ∈ m^(i+1) → b (s (i+1) x) = 0

theorem main : ∀ {K A G : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing G] [Algebra K G] (a : A →ₐ[K] K) (b : G →ₐ[K] K)
    (m : Ideal A), (∀ x, x ∈ m ↔ a x = 0) →
    (∀ x, (∀ n : ℕ, x ∈ m^n) → x = 0) →
    ∀ q : K, Dilation m q → ConeRing m a b →
    ∃ e : A ≃ₐ[K] G, ∀ x, b (e x) = a x := by
  sorry

end OMA.S_mo_186556
