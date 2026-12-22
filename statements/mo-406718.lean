import Mathlib

/-!
# Ind-etale vs weakly etale

Source: https://mathoverflow.net/questions/406718 (AlexIvanov, 21 October 2021)
Credit: @sobrien032

Question (MathOverflow 406718). Do someone know

1. An example of a weakly etale map (of affine schemes), which is not ind-etale, resp.
2. An example of an ind-etale map (of affine schemes), which violates fpqc-descent?

`main` states the affirmative answer to both parts.

Conventions:
* A map of affine schemes is expressed by its opposite unital homomorphism of commutative
  rings. An `Algebra A B` gives the homomorphism `A → B`.
* `Algebra.WeaklyEtale A B` means that `A → B` and the multiplication map
  `B ⊗[A] B → B` are flat. The latter represents the diagonal.
* `EtaleHom` is Mathlib's étale property on the category of commutative rings.
  `IndEtale` uses Mathlib's filtered-colimit construction for morphism properties. The
  stages are étale over the fixed base ring and their colimit is the target ring over that
  base. The rings and indexing categories are small in the fixed Lean universe.
* Following the asker's clarification, failure of fpqc descent means that `A → B` is
  weakly étale and fails to be ind-étale, `A → A'` is faithfully flat, and the base
  change `A' → A' ⊗[A] B` is ind-étale. For affine schemes faithfully flat ring maps
  give fpqc covers. The tensor order uses the canonical left `A'`-algebra structure.
* The two preliminary results and the finite-presentation observation are background
  for the two existence claims. The observation is a consequence of the requested
  properties and is omitted as a separate assertion.
-/

open CategoryTheory
open scoped TensorProduct

namespace OMA.S_mo_406718

/-- Étale homomorphisms in the category of commutative rings. -/
abbrev EtaleHom : MorphismProperty CommRingCat.{0} :=
  RingHom.toMorphismProperty (fun f => f.Etale)

/-- A filtered colimit of étale algebras over the source ring. -/
abbrev IndEtale : MorphismProperty CommRingCat.{0} :=
  MorphismProperty.ind.{0} EtaleHom

theorem main :
    (∃ (A B : Type) (_ : CommRing A) (_ : CommRing B) (_ : Algebra A B),
      Algebra.WeaklyEtale A B ∧ ¬ IndEtale (CommRingCat.ofHom (algebraMap A B))) ∧
    (∃ (A B A' : Type) (_ : CommRing A) (_ : CommRing B) (_ : CommRing A')
      (_ : Algebra A B) (_ : Algebra A A'),
      Module.FaithfullyFlat A A' ∧ Algebra.WeaklyEtale A B ∧
        ¬ IndEtale (CommRingCat.ofHom (algebraMap A B)) ∧
        IndEtale (CommRingCat.ofHom (algebraMap A' (A' ⊗[A] B)))) := by
  sorry

end OMA.S_mo_406718
