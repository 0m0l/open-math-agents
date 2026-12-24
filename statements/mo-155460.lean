import Mathlib

/-!
# Algebraic characters and quasi-characters of reductive algebraic group over non-archimedean local field

Source: https://mathoverflow.net/questions/155460
Asker: JJH
Credit: @evnsnclr

Question 2 asks whether, after choosing a basis of the algebraic character lattice of
a reductive group over a non-archimedean local field, every quasi-character of its
rational points is a product of quasi-characters of the field units pulled back along
the basis characters.

Not stated here: Question 1 concerns the image of the valuation pairing, a separate
assertion. The request for references and the follow-up questions in the comments are
outside Question 2.

The opening sentence specifies a non-archimedean local field. The statement uses
Mathlib's local field class and includes both characteristics. In the same sentence,
reductive algebraic group has its usual connected meaning, also used in the comment
that the quotient by the derived group is a torus. The group is presented by its
commutative coordinate Hopf algebra. Smoothness includes finite presentation.
Over the algebraic closure the group is Zariski connected and has trivial connected
normal unipotent radical. A faithful regular matrix representation detects unipotence.
The topology of the rational points is the topology of evaluation on the coordinate
ring, which is already induced by evaluation on any finite set of algebra generators.

The phrase 'lattice of algebraic characters' refers to characters defined over the
base field, as required by the expression with quasi-characters of the base field
units. Such characters are the group-like elements of the coordinate Hopf algebra.
The sentence 'we can choose a basis' is represented by a fixed arbitrary integral basis.

The phrase 'factors through an open compact subgroup' means that the kernel contains
a compact open subgroup, so the homomorphism factors through the quotient by its
open kernel. This is the reading used in the determinant-mod-powers counterexample
that JJH accepts at https://mathoverflow.net/questions/155460#comment398219_155460.
The same convention applies on the field units.

Numerical controls over the 3-adics: on the split multiplicative group, for input
integers 1 through 27, the valuation-parity character agreed with its expression
using either basis exponent, 1 or -1. For the projective rank-two example, integer
matrices with entries from -3 through 3 and nonzero determinant gave 1360 positive
and 752 negative signs under determinant valuation parity. Scaling by 1, -1, 2, 3
or 9 preserved every sign. The matrix with diagonal entries 3 and 1 gave -1, whereas
the empty product for the trivial algebraic character lattice gives 1.
-/

namespace OMA.S_mo_155460

open scoped TensorProduct BigOperators

/-- Rational points of an affine group, with convolution as group multiplication. -/
abbrev Points (F A : Type*) [Field F] [CommRing A] [Algebra F A] :=
  WithConv (A →ₐ[F] F)

instance (F A : Type*) [Field F] [CommRing A] [Algebra F A] [TopologicalSpace F] :
    TopologicalSpace (Points F A) :=
  TopologicalSpace.induced (fun g : Points F A => (fun a : A => g a)) inferInstance

/-- The Zariski topology on points over an algebraically closed field. -/
abbrev zariskiTopology (K B : Type*) [Field K] [CommRing B] [Algebra K B] :
    TopologicalSpace (Points K B) :=
  TopologicalSpace.generateFrom {s | ∃ b : B, s = {g | g b ≠ 0}}

/-- Smoothness, geometric connectedness, and triviality of the unipotent radical. -/
def IsReductive (F A : Type*) [Field F] [CommRing A] [HopfAlgebra F A] : Prop :=
  let K := AlgebraicClosure F
  let B := K ⊗[F] A
  letI := zariskiTopology K B
  Algebra.Smooth F A ∧ IsConnected (Set.univ : Set (Points K B)) ∧
    ∃ (n : ℕ) (M : Matrix.GeneralLinearGroup (Fin n) B),
      let ρ := fun g : Points K B => Matrix.GeneralLinearGroup.map g.ofConv.toRingHom M
      Function.Injective ρ ∧ (∀ g h, ρ (g * h) = ρ g * ρ h) ∧
        ∀ (U : Subgroup (Points K B)), U.Normal →
          IsClosed (U : Set (Points K B)) → IsConnected (U : Set (Points K B)) →
          (∀ g ∈ U, IsNilpotent ((↑(ρ g) : Matrix (Fin n) (Fin n) K) - 1)) →
          U = ⊥

/-- Evaluation of an algebraic character at a rational point. -/
noncomputable def evalCharacter {F A : Type*} [Field F] [CommRing A] [HopfAlgebra F A]
    (ν : GroupLike F A) (g : Points F A) : Fˣ :=
  Units.map g.ofConv.toMonoidHom (GroupLike.toUnits F ν)

def IsQuasiCharacter {H : Type*} [Group H] [TopologicalSpace H] (χ : H →* ℂˣ) : Prop :=
  ∃ U : Subgroup H, IsOpen (U : Set H) ∧ IsCompact (U : Set H) ∧ U ≤ χ.ker

theorem main : ∀ (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (A : Type*) [CommRing A] [HopfAlgebra F A]
    (_hG : IsReductive F A) (r : ℕ) (ν : Module.Basis (Fin r) ℤ (Additive (GroupLike F A)))
    (χ : Points F A →* ℂˣ) (_hχ : IsQuasiCharacter χ),
    ∃ ω : Fin r → (Fˣ →* ℂˣ), (∀ i, IsQuasiCharacter (ω i)) ∧
      ∀ g : Points F A, χ g = ∏ i, ω i (evalCharacter (Additive.toMul (ν i)) g) := by
  sorry

end OMA.S_mo_155460
