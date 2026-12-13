import Mathlib

/-!
# Automorphisms of Riemann surfaces

Asked by Soluble at https://mathoverflow.net/questions/59399.
Credit: @evnsnclr

Given two epimorphisms from the same hyperbolic triangle group of signature
(2,3,7) onto the same Hurwitz group, with distinct surface kernels, are the
two quotient Riemann surfaces necessarily non-biholomorphic?

The first paragraph places the group with presentation
⟨a,b | a² = b³ = (ab)⁷ = 1⟩ in PSL₂(ℝ). A faithful discrete cocompact
realization supplies that triangle group and its Möbius action. Both maps use
the same realization. The Hurwitz group is finite, and the two epimorphisms
with surface kernels exhibit it as a Hurwitz quotient. For the surface kernels
in the second paragraph, freeness of the kernel action means that the
uniformizing quotient has no orbifold points. Finite index gives compact
surface quotients. The final paragraph asks about
isomorphism of the quotients as Riemann surfaces. Holomorphicity is tested in
local lifts along the orbit projections of the upper half-plane.

Not stated here: The equal-kernel observation and the identification of the
automorphism groups with G are background to the nonisomorphism question.

Controls used exact matrix arithmetic modulo sign. In PSL₂(𝔽₇) and PSL₂(𝔽₁₃)
the tested generator pairs had orders 2, 3 and 7 for a, b and ab, respectively,
and generated groups of sizes 168 and 1092. Simultaneous conjugation gave
different epimorphisms with the same kernel. Two tested epimorphisms to
PSL₂(𝔽₁₃) had distinct kernels, as the word (ababb)⁷ mapped to the identity
for the first and to a nonidentity matrix class for the second. The two pairs
used the common a = ((0,1),(12,0)) and used b = ((2,2),(5,12)) and
b = ((2,4),(9,12)), respectively. These checks concern the algebraic inputs
to the question.
-/

namespace OMA.S_mo_59399

open scoped MatrixGroups UpperHalfPlane Manifold ContDiff Topology
open Filter

universe u

abbrev TriangleGroup :=
  PresentedGroup ({(FreeGroup.of false) ^ 2, (FreeGroup.of true) ^ 3,
    (FreeGroup.of false * FreeGroup.of true) ^ 7} : Set (FreeGroup Bool))

noncomputable instance : MulAction PSL(2, ℝ) ℍ :=
  MulAction.compHom ℍ Matrix.ProjectiveSpecialLinearGroup.toPGL

abbrev OrbitQuotient (K : Subgroup PSL(2, ℝ)) :=
  MulAction.orbitRel.Quotient K ℍ

noncomputable def project (K : Subgroup PSL(2, ℝ)) : ℍ → OrbitQuotient K :=
  Quotient.mk''

structure TriangleRealization where
  embedding : TriangleGroup →* PSL(2, ℝ)
  faithful : Function.Injective embedding
  discrete : DiscreteTopology embedding.range
  cocompact : CompactSpace (OrbitQuotient embedding.range)

def ActsFreely (K : Subgroup PSL(2, ℝ)) : Prop :=
  ∀ (g : K) (z : ℍ), g • z = z → g = 1

def QuotientHolomorphic {K L : Subgroup PSL(2, ℝ)}
    (f : OrbitQuotient K → OrbitQuotient L) : Prop :=
  ∀ z : ℍ, ∃ lift : ℍ → ℍ, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω lift z ∧
    ∀ᶠ w in 𝓝 z, project L (lift w) = f (project K w)

def Biholomorphism (K L : Subgroup PSL(2, ℝ)) :=
  {e : OrbitQuotient K ≃ OrbitQuotient L //
    QuotientHolomorphic e ∧ QuotientHolomorphic e.symm}

theorem main :
    ∀ (Γ : TriangleRealization) {G : Type u} [Group G] [Finite G]
    (f₁ f₂ : TriangleGroup →* G),
    Function.Surjective f₁ → Function.Surjective f₂ →
    ActsFreely (f₁.ker.map Γ.embedding) → ActsFreely (f₂.ker.map Γ.embedding) →
    f₁.ker ≠ f₂.ker →
    ¬ Nonempty (Biholomorphism (f₁.ker.map Γ.embedding) (f₂.ker.map Γ.embedding)) := by
  sorry

end OMA.S_mo_59399
