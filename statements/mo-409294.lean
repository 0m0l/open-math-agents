import Mathlib

/-!
# Tensor product of representations on a compact quantum group

Source: https://mathoverflow.net/questions/409294
Question by Andromeda · Credit: @Cameron-Lyons

The question asks for a quick criterion for the exact ordered product on
the given H ⊗ K, comparable to the inclusion test for a direct sum.

We give a matrix-unit test for arbitrary Hilbert bases. The result is
stated in the greater generality of multiplier algebras with the indicated
matrix coordinates. Here is the dictionary for every compact quantum group.

* A = C(𝔾), D = 𝒦(H ⊗ K) ⊗ A and E = 𝒦(H ⊗ K) ⊗ A ⊗ A, spatially.
  The maps d, l, r are the unital extensions to multipliers of id ⊗ Δ
  and the insertions into the first and second copies of A respectively.
* On H use w i = eᵢ₀, p = e₀₀, and on K use f j = eⱼ₀, q = e₀₀.
  All three maps agree on these constants. Finite range sums converge
  strictly to 1 by approximation on finite matrices. In the pq corner
  the two copies of A commute. These are all the layout conditions.
* away f x means precisely x = X₁₃. Commuting with the column and
  its adjoint gives commutation with all K matrix units. The matrix
  in K then has identical diagonal entries and zero off-diagonal entries.
  Each diagonal entry acts on both sides of the single-coordinate
  corner 𝒦(H) ⊗ A and hence is a multiplier there. Similarly away w y
  means y = Y₂₃. Thus tensor means Z = X₁₃ Y₂₃ for representations X,Y.
  With a zero Hilbert leg take singleton indices and zero matrix units
  in the zero joint algebras. The zero product is realized by identities.

For a proposed X only the intertwining relations on w i are needed.
For an unspecified X first test that z wᵢ z⁻¹ is horizontal for each i.
Then solve for one horizontal column v, with inverse row a (v* in the
unitary case). Its covariance equation uses only that column. The
factors are unique once v is fixed. No finiteness or separability is used.
-/

namespace OMA.S_mo_409294
noncomputable section
open Filter Topology
open scoped MultiplierAlgebra
universe u v w z

/-- Operators commuting with the constants on a specified Hilbert leg.
Both a matrix unit and its adjoint are tested. -/
def away {I B : Type*} [CStarAlgebra B] (f : I → B) (x : B) : Prop :=
  ∀ i, Commute x (f i) ∧ Commute x (star (f i))

/-- The first column wᵢ = eᵢ₀ of the H matrix units, with p=e₀₀.
The finite sums of range projections tend strictly to the identity. -/
def ranges {I B : Type*} [CStarAlgebra B] (w : I → B) (s : Finset I) :=
  ∑ i ∈ s, w i * star (w i)

def total {I D : Type*} [NonUnitalCStarAlgebra D] (w : I → 𝓜(ℂ, D)) : Prop :=
  ∀ a : D, Tendsto (fun s => (ranges w s).fst a) atTop (𝓝 a) ∧
    Tendsto (fun s => (ranges w s).snd a) atTop (𝓝 a)

def column {I B : Type*} [CStarAlgebra B] (p : B) (w : I → B) : Prop :=
  (∀ i, w i * p = w i) ∧ (∀ i, star (w i) * w i = p) ∧
    (∀ i j, i ≠ j → star (w i) * w j = 0) ∧ star p = p ∧ p * p = p

/-- The matrix units are constant in the coefficient legs. Both before
and after insertion, their finite ranges exhaust the Hilbert leg. -/
def leg {I D E : Type*} [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra E]
    (d l r : 𝓜(ℂ, D) →⋆ₐ[ℂ] 𝓜(ℂ, E)) (p : 𝓜(ℂ, D)) (w : I → 𝓜(ℂ, D)) : Prop :=
  column p w ∧ (∃ i, w i = p) ∧ total w ∧ total (fun i => d (w i)) ∧
    (∀ i, d (w i) = l (w i)) ∧ (∀ i, d (w i) = r (w i))

/-- Hilbert legs H,K and the maps id ⊗ Δ, id ⊗ (a ↦ a ⊗ 1),
id ⊗ (a ↦ 1 ⊗ a). In the rank-one corner c = pq the two insertions
of coefficients commute, as in A ⊗ A. -/
def layout {I J D E : Type*} [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra E]
    (d l r : 𝓜(ℂ, D) →⋆ₐ[ℂ] 𝓜(ℂ, E)) (p q : 𝓜(ℂ, D))
    (w : I → 𝓜(ℂ, D)) (f : J → 𝓜(ℂ, D)) : Prop :=
  leg d l r p w ∧ leg d l r q f ∧ (∀ i, away f (w i)) ∧
    ∀ a b, Commute (r (p * q * a * (p * q))) (l (p * q * b * (p * q)))

/-- Use unitary = true for unitary representations and false for
general invertible representations. The inverse is recorded explicitly. -/
def rep {B C : Type*} [CStarAlgebra B] [CStarAlgebra C] (unitary : Bool)
    (d l r : B →⋆ₐ[ℂ] C) (x xi : B) : Prop :=
  (xi * x = 1 ∧ x * xi = 1) ∧ (unitary = true → xi = star x) ∧ d x = l x * r x

/-- Exact ordered tensor product on the given H ⊗ K. -/
def tensor {I J B C : Type*} [CStarAlgebra B] [CStarAlgebra C] (unitary : Bool)
    (d l r : B →⋆ₐ[ℂ] C) (w : I → B) (f : J → B) (z x y : B) : Prop :=
  away f x ∧ away w y ∧ (∃ xi, rep unitary d l r x xi) ∧
    (∃ yi, rep unitary d l r y yi) ∧ z = x * y

/-- Test a single H-column v. In the unitary convention the row a
is fixed as v*. Neither factor occurs in the test. -/
def pivot {J B C : Type*} [CStarAlgebra B] [CStarAlgebra C] (unitary : Bool)
    (d l r : B →⋆ₐ[ℂ] C) (f : J → B) (p z zi v : B) : Prop :=
  away f v ∧ v * p = v ∧
    (∃ a : B, (unitary = true → a = star v) ∧ p * a = a ∧ a * v = p ∧ v * a = z * p * zi) ∧
    d v = l z * r v * l (zi * v)

/-- Unspecified factors, factors with a prescribed initial column, a
given first factor, and finally a given pair of factors. -/
theorem main :
    ∀ {I : Type u} {J : Type v} {D : Type w} {E : Type z}
      [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra E]
      (d l r : 𝓜(ℂ, D) →⋆ₐ[ℂ] 𝓜(ℂ, E)) (p q : 𝓜(ℂ, D))
      (w : I → 𝓜(ℂ, D)) (f : J → 𝓜(ℂ, D)),
      layout d l r p q w f →
      ∀ (unitary : Bool) (z zi : 𝓜(ℂ, D)), rep unitary d l r z zi →
      ((∃ x y, tensor unitary d l r w f z x y) ↔
        (∀ i, away f (z * w i * zi)) ∧ ∃ v, pivot unitary d l r f p z zi v) ∧
      (∀ v, ((∀ i, away f (z * w i * zi)) ∧ pivot unitary d l r f p z zi v) ↔
        ∃! xy : 𝓜(ℂ, D) × 𝓜(ℂ, D),
          tensor unitary d l r w f z xy.1 xy.2 ∧ xy.1 * p = v) ∧
      ∀ x xi, away f x → rep unitary d l r x xi →
        ((∃ y, tensor unitary d l r w f z x y) ↔
          ∀ i, z * w i = x * w i * xi * z) ∧
        ∀ y yi, away w y → rep unitary d l r y yi →
          (z = x * y ↔ (∀ i, z * w i = x * w i * xi * z) ∧ z * p = x * p * y) := by
  sorry

end
end OMA.S_mo_409294
