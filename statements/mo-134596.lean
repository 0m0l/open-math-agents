import Mathlib

/-!
# Descent of formal smoothness along a formally smooth fpqc morphism

Source: https://mathoverflow.net/questions/134596 (prochet, 2013-06-24; CC BY-SA).
Credit: @Toolbloxindex

For schemes X and Y over a field k, the claim is that Y is formally smooth over k
if X is formally smooth over k and the k-morphism f from X to Y is fpqc and
formally smooth. The question asks, “let $f:X\rightarrow Y$ a fpqc morphism such that $f$ is formally smooth and $X$ formally smooth, do we have $Y$ formally smooth?”

Conventions: The field k, the schemes, and the commutative test rings use a common
universe. A k-scheme has a structure map to Mathlib's spectrum of k, and f
commutes with these structure maps. An fpqc morphism is flat, surjective, and
quasi-compact in Mathlib's sense. Formal smoothness of a morphism means having
the categorical right lifting property against affine square-zero closed
immersions, presented by spectra of surjective commutative ring maps with
square-zero kernel. For a k-scheme this property applies to its structure map.

Not stated here: The local projectivity of the sheaf of differentials, the
descent of projectivity used to obtain it, and the reformulation via the
vanishing of the first cotangent homology sheaf.
-/

namespace OMA.S_mo_134596

open CategoryTheory AlgebraicGeometry

universe u

/-- A scheme morphism is formally smooth if every square against an affine
square-zero closed immersion admits a lift. -/
def FormallySmooth {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  ∀ (R S : CommRingCat.{u}) (π : R ⟶ S),
    (Function.Surjective π.hom → (RingHom.ker π.hom) ^ 2 = ⊥ →
      HasLiftingProperty (Scheme.Spec.map π.op) f)

theorem main :
    ∀ (k : Type u) [Field k] (X Y : Scheme.{u})
      (sX : X ⟶ Spec (CommRingCat.of k)) (sY : Y ⟶ Spec (CommRingCat.of k))
      (f : X ⟶ Y),
      (f ≫ sY = sX →
        (Flat f ∧ Surjective f ∧ QuasiCompact f) →
        FormallySmooth f → FormallySmooth sX → FormallySmooth sY) := by
  sorry

end OMA.S_mo_134596
