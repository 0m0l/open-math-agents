import Mathlib

/-!
# On Artin-Hironaka lemma and Galois theory

Source: https://mathoverflow.net/questions/134324/on-artin-hironaka-lemma-and-galois-theory

This answers the second question about lifting a prescribed isomorphism at
the same truncation level. Take the ground field to be the rationals. One
finite flat algebra has a Galois and étale generic fiber and admits a
non-liftable automorphism at every positive level. We may take the second
algebra in the question to be the same algebra.
-/

open scoped TensorProduct

namespace OMA.S_mo_134324

abbrev A := PowerSeries ℚ
abbrev K := FractionRing A

noncomputable def t : A := PowerSeries.X

noncomputable def truncIdeal (B : Type) [CommRing B] [Algebra A B] (n : ℕ) : Ideal B :=
  Ideal.span ({(algebraMap A B t)^n} : Set B)

/-- The actual generic fiber is isomorphic, as a K-algebra, to a Galois field. -/
def HasGaloisEtaleGenericFiber (B : Type) [CommRing B] [Algebra A B] : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra K L),
    Nonempty ((K ⊗[A] B) ≃ₐ[K] L) ∧ IsGalois K L ∧ Algebra.Etale K L

def LiftsAt (B : Type) [CommRing B] [Algebra A B] (n : ℕ)
    (e : (B ⧸ truncIdeal B n) ≃ₐ[A] (B ⧸ truncIdeal B n)) : Prop :=
  ∃ f : B ≃ₐ[A] B, ∀ b : B,
    Ideal.Quotient.mk (truncIdeal B n) (f b) = e (Ideal.Quotient.mk (truncIdeal B n) b)

theorem main :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra A B),
      Module.Finite A B ∧ Module.Flat A B ∧ HasGaloisEtaleGenericFiber B ∧
      ∀ n : ℕ, 0 < n →
        ∃ e : (B ⧸ truncIdeal B n) ≃ₐ[A] (B ⧸ truncIdeal B n), ¬ LiftsAt B n e := by
  sorry

end OMA.S_mo_134324
