import Mathlib
/-! # The Order of Approximation of a Rational Map
https://mathoverflow.net/questions/249243

Test intrinsicness on the smooth irreducible variety P³ itself. For a homogeneous
coordinate presentation of P³, restrict to W=1. The identity embedding has affine
coordinates a,b,c; the degree-two Veronese has the nine nonconstant monomials of
degree ≤2. Both present exactly the same source and use the same rational map,
given by the three homogeneous cubics below. No number for this map and target
can be the minimum in every such presentation.
-/
namespace OMA.S_mo_249243
abbrev K := LaurentSeries ℂ
abbrev EmbeddingCoords := K → K → K → List K
def identityChart : EmbeddingCoords := fun a b c => [a,b,c]
noncomputable def veroneseChart : EmbeddingCoords := fun a b c => [a,b,c,a^2,a*b,a*c,b^2,b*c,c^2]
noncomputable def cubicMap (z : Fin 4 → K) : Fin 3 → K := ![z 1 ^ 3,z 2 ^ 3,z 2 ^ 2 * z 3]
def reducesTo (s : K) (u : ℂ) : Prop := 0 ≤ s.order ∧ s.coeff 0 = u
def attainable (E : EmbeddingCoords) (F : (Fin 4 → K) → Fin 3 → K) (y : Fin 3 → ℂ) (k : ℕ) : Prop := ∃ a b c : K, (∀ i, reducesTo (F ![1,a,b,c] i) (y i)) ∧ ∀ s ∈ E a b c, -(k : ℤ) ≤ s.order

theorem main : ¬ ∃ k : ℕ, ∀ E ∈ [identityChart, veroneseChart], IsLeast {j | attainable E cubicMap ![1,0,1] j} k := by sorry
end OMA.S_mo_249243
