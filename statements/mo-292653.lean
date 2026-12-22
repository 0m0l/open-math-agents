import Mathlib

/-!
# On an inequality concerning the strict cohomological dimension of a profinite group

Source: https://mathoverflow.net/questions/292653
Asked by: user44591

Let H be a closed normal subgroup of a profinite group G and let p be a prime.
If the p-cohomological dimension of G/H is nonzero, the claim is that the strict
p-cohomological dimension of G is at most the strict p-cohomological dimension
of G/H plus the p-cohomological dimension of H.

The opening paragraph specifies a profinite group and a closed normal subgroup.
We use a compact Hausdorff totally disconnected topological group, the subspace
topology on H and the quotient topology on G/H. The reference to Serre's book
specifies the dimension conventions. Cohomology is continuous, with discrete
abelian coefficients and a continuous action. Ordinary dimension tests torsion
coefficients and strict dimension tests all discrete coefficients, as in the
question's phrase “for all discrete G-modules”. In both dimensions one tests
for nonzero p-primary cohomology, equivalently for a nonzero class killed by p.
The supremum of the witnessing degrees is taken in the extended naturals,
so unbounded degrees give infinity. A cohomology class is represented by a
continuous cocycle with finite image by compactness. A nonzero class killed
by p can therefore be witnessed using the coefficient submodule generated
by the finitely many orbits of the values of the cocycle and of a cochain
witnessing that p times it is a coboundary. Each of those orbits is finite
by continuity and discreteness. This allows coefficients in the group universe.

For the split product of two copies of the additive 3-adic integers, with H
one factor, the dimension comparison is 3 ≤ 2 + 1. For a split extension
test with a generator acting by diag(4, 4⁻¹) on two copies of the additive
3-adic integers, take H to be the second coordinate. On ℤ/3ᵏ for k = 1
through 5, enumerating the scalar coinvariants gave order 3 for the inverse
scalar of the first coordinate and order 3ᵏ for the inverse determinant.
Under the coefficient embeddings given by multiplication by 3, the former
coinvariants map to zero and the latter embed.

Not stated here: the auxiliary spectral sequence vanishing question and the
different inequality in the update, since the opening inequality is the claim
under question.
-/

namespace OMA.S_mo_292653

universe u

/-- There is a nonzero p-primary class in continuous cohomology in degree n. -/
def HasPClass {K : Type u} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    (p n : ℕ) (A : TopRep.{u} ℤ K) : Prop :=
  ∃ a : continuousCohomology n A, a ≠ 0 ∧ p • a = 0

/-- The p-cohomological dimension computed on torsion discrete modules. -/
noncomputable def cdP (p : ℕ) (K : Type u) [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] : ℕ∞ :=
  ⨆ (n : ℕ) (_ : ∃ A : TopRep.{u} ℤ K, DiscreteTopology A ∧
    Continuous (fun ga : K × A => A.ρ ga.1 ga.2) ∧ IsAddTorsion A ∧ HasPClass p n A),
    (n : ℕ∞)

/-- The strict p-cohomological dimension computed on all discrete modules. -/
noncomputable def scdP (p : ℕ) (K : Type u) [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] : ℕ∞ :=
  ⨆ (n : ℕ) (_ : ∃ A : TopRep.{u} ℤ K, DiscreteTopology A ∧
    Continuous (fun ga : K × A => A.ρ ga.1 ga.2) ∧ HasPClass p n A), (n : ℕ∞)

theorem main : ∀ (p : ℕ), p.Prime → ∀ (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (H : Subgroup G) [H.Normal], IsClosed (H : Set G) → cdP p (G ⧸ H) ≠ 0 →
    scdP p G ≤ scdP p (G ⧸ H) + cdP p H := by
  sorry

end OMA.S_mo_292653
