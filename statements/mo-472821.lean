import Mathlib

/-!
# Is being $S_2$ an étale-local property?

Source: https://mathoverflow.net/questions/472821 (Rudyard, 8 June 2024)
Credit: @sobrien032

Question: "I know that normality is étale local i.e., if we have $Y\rightarrow X$ étale with $X$
normal then $Y$ is normal. But is this true if we replace "normal" with "satisfies Serre's $S_2$"?
More generally, does it hold for Serre's $S_k$?"

`main` states the affirmative answer for every `k : ℕ` (including `k = 2`), in the standard
algebraic geometry sense of being an étale-local property of locally Noetherian schemes
(Stacks Project, Tag 0348 and Tag 0352).

Definitions and conventions:
* `localRingDepth R : ℕ∞` is the depth of a local ring `R`, defined as the supremum in `ℕ∞` of the
  lengths of `R`-regular sequences (`RingTheory.Sequence.IsRegular R rs`) whose entries all lie in
  `IsLocalRing.maximalIdeal R`. For a Noetherian local ring this coincides with the common length
  of all maximal regular sequences in the maximal ideal.
* `SatisfiesSerreS k X` states Serre's condition `(S_k)` for a scheme `X` (Stacks Project,
  Tag 0342): for every point `x : X`,
  `min (k : WithBot ℕ∞) (ringKrullDim (X.presheaf.stalk x)) ≤ localRingDepth (X.presheaf.stalk x)`.
  Here `k : ℕ` ranges over all nonnegative integers (`k = 2` is Serre's `(S_2)`).
* Following Stacks Project Tag 0342, Serre's `(S_k)` is considered for locally Noetherian schemes
  (`AlgebraicGeometry.IsLocallyNoetherian X`; note that any scheme étale over a locally Noetherian
  scheme is automatically locally Noetherian).
* Following Stacks Project Tag 0348, being étale-local consists of both:
  1. Stability under étale morphisms (ascending): for any étale morphism `f : Y ⟶ X`
     (`AlgebraicGeometry.Etale f`), if `X` satisfies `(S_k)` then `Y` satisfies `(S_k)`. This is
     also the direction explicitly highlighted by the asker's "i.e." clause.
  2. Descent along étale coverings (descending): for any étale covering
     `𝒰 : X.Cover Scheme.etalePrecoverage` (a jointly surjective family of étale morphisms into
     `X`), if every `𝒰.X i` satisfies `(S_k)` then `X` satisfies `(S_k)`.
* The second paragraph of the question ("Say `Y → X` is finite étale, then `Y` is proper. So maybe
  we can use proper base change to conclude by the cohomological characterization of `S_k`") is a
  tentative proof idea rather than part of the mathematical claim, so it is not stated.
-/

namespace OMA.S_mo_472821

open AlgebraicGeometry CategoryTheory

universe u v

/-- The depth of a local ring `R`, defined as the supremum in `ℕ∞` of the lengths of `R`-regular
sequences contained in the maximal ideal of `R`. -/
noncomputable def localRingDepth (R : Type*) [CommRing R] [IsLocalRing R] : ℕ∞ :=
  ⨆ (rs : { rs : List R // (∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal R) ∧
      RingTheory.Sequence.IsRegular R rs }), (rs.1.length : ℕ∞)

/-- A scheme `X` satisfies Serre's condition `(S_k)` if for every point `x : X`, the depth of the
stalk `𝒪_{X, x}` is at least `min k (dim 𝒪_{X, x})`. -/
def SatisfiesSerreS (k : ℕ) (X : Scheme.{u}) : Prop :=
  ∀ x : X, min (k : WithBot ℕ∞) (ringKrullDim (X.presheaf.stalk x)) ≤
    (localRingDepth (X.presheaf.stalk x) : WithBot ℕ∞)

/-- For every `k : ℕ`, Serre's property `(S_k)` is étale-local on locally Noetherian schemes:
it is preserved by arbitrary étale morphisms and descends along arbitrary étale coverings. -/
theorem main :
    ∀ (k : ℕ) (X : Scheme.{u}) [IsLocallyNoetherian X],
      (∀ (Y : Scheme.{u}) (f : Y ⟶ X) [Etale f],
        SatisfiesSerreS k X → SatisfiesSerreS k Y) ∧
      (∀ (𝒰 : X.Cover.{v} Scheme.etalePrecoverage),
        (∀ i, SatisfiesSerreS k (𝒰.X i)) → SatisfiesSerreS k X) := by
  sorry

end OMA.S_mo_472821
