import Mathlib

/-!
# Algebraic de Rham complex and base change under scalar extension (localization and reduction mod `I`)

Source: https://mathoverflow.net/q/403667 (question body).

In the question body, the author discusses the algebraic de Rham complex `Ω^*_{S/R}` of a scheme
(or formal lift `𝔛` over `W(k)` with special fiber `X` over `k` and generic fiber `𝔛_η` over
`W(k)[1/p]`), recalling the reduction isomorphism `Ω^*_{𝔛/W(k)} / p ≅ Ω^*_{X/k}` and asking about
obtaining the de Rham complex of the generic fiber via extension of scalars to `W(k)[1/p]`.

We formalize the construction, functoriality, and general base-change theorem for the algebraic
de Rham complex `Ω^*_{S/R} := ExteriorAlgebra S Ω[S⁄R]` over any commutative base ring `R` and
commutative `R`-algebra `S` (with degree-`n` piece `deg R S n := Submodule.span S (Set.range (ExteriorAlgebra.ιMulti S n))`):
1. **De Rham differential:** There exists an `R`-linear map `d : Ω^*_{S/R} →ₗ[R] Ω^*_{S/R}` such
   that `d (algebraMap S _ s) = ι (KaehlerDifferential.D R S s)`, `d (ι (s • D R S t)) = ι (D R S s) * ι (D R S t)`,
   `d` satisfies the graded Leibniz rule `d (x * y) = d x * y + α x * d y` (where `α` is the parity
   involution `ExteriorAlgebra.lift S (-ι)`), `d ∘ d = 0`, and `d` maps `deg R S n` into
   `deg R S (n + 1)` for every `n : ℕ`.
2. **Base change for any pushout square:** For any commutative `R`-algebra `R'` and `S'` with
   `[Algebra R' S'] [Algebra S S'] [IsScalarTower R R' S'] [IsScalarTower R S S'] [Algebra.IsPushout R R' S S']`,
   there is an `R'`-algebra equivalence `e : R' ⊗[R] Ω^*_{S/R} ≃ₐ[R'] Ω^*_{S'/R'}` carrying
   `r' ⊗ₜ algebraMap S _ s` to `algebraMap S' _ (algebraMap S S' s) * algebraMap R' _ r'` and
   `r' ⊗ₜ ι (D R S s)` to `r' • ι (D R' S' (algebraMap S S' s))`, preserving every degree `n`, and
   intertwining `id ⊗ d` with `d'`.
3. **Localization and quotient pushout instances:** Both special cases referenced in the question
   body are verified to satisfy `Algebra.IsPushout` (hence inherit the full de Rham base-change
   isomorphism above):
   - localization at any submonoid `M : Submonoid R` (e.g. `Submonoid.powers p`, giving
     `R[1/p] ⊗[R] Ω^*_{S/R} ≃ₐ[R[1/p]] Ω^*_{S[1/p]/R[1/p]}`), and
   - reduction modulo any ideal `I : Ideal R` (e.g. `I = (p)`, giving
     `(R ⧸ I) ⊗[R] Ω^*_{S/R} ≃ₐ[R ⧸ I] Ω^*_{(S ⧸ I·S)/(R ⧸ I)}`).

We do not formalize adic-space topologies, de Rham–Witt complexes, or formal-scheme completions.

Credit: @yhay81
-/

namespace OMA.S_mo_403667

open TensorProduct

universe u

theorem main : ∀ (R : Type u) (S : Type u) [CommRing R] [CommRing S] [Algebra R S], let dR (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] := ExteriorAlgebra B (KaehlerDifferential A B); let deg (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] (n : ℕ) : Submodule B (dR A B) := Submodule.span B (Set.range (ExteriorAlgebra.ιMulti B (M := KaehlerDifferential A B) n)); let parity (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] : dR A B →ₐ[B] dR A B := ExteriorAlgebra.lift B ⟨-ExteriorAlgebra.ι B, fun m => by change (-ExteriorAlgebra.ι B m) * (-ExteriorAlgebra.ι B m) = 0; rw [neg_mul_neg, ExteriorAlgebra.ι_sq_zero]⟩; (∃ d : dR R S →ₗ[R] dR R S, (∀ s : S, d (algebraMap S (dR R S) s) = ExteriorAlgebra.ι S (KaehlerDifferential.D R S s)) ∧ (∀ s t : S, d (ExteriorAlgebra.ι S (s • KaehlerDifferential.D R S t)) = ExteriorAlgebra.ι S (KaehlerDifferential.D R S s) * ExteriorAlgebra.ι S (KaehlerDifferential.D R S t)) ∧ (∀ x y : dR R S, d (x * y) = d x * y + parity R S x * d y) ∧ (∀ x : dR R S, d (d x) = 0) ∧ (∀ (n : ℕ) (x : dR R S), x ∈ deg R S n → d x ∈ deg R S (n + 1)) ∧ (∀ (R' S' : Type u) [CommRing R'] [CommRing S'] [Algebra R R'] [Algebra R' S'] [Algebra S S'] [Algebra R S'] [IsScalarTower R R' S'] [IsScalarTower R S S'] [Algebra.IsPushout R R' S S'] (d' : dR R' S' →ₗ[R'] dR R' S'), (∀ s' : S', d' (algebraMap S' (dR R' S') s') = ExteriorAlgebra.ι S' (KaehlerDifferential.D R' S' s')) → (∀ s' t' : S', d' (ExteriorAlgebra.ι S' (s' • KaehlerDifferential.D R' S' t')) = ExteriorAlgebra.ι S' (KaehlerDifferential.D R' S' s') * ExteriorAlgebra.ι S' (KaehlerDifferential.D R' S' t')) → (∀ x y : dR R' S', d' (x * y) = d' x * y + parity R' S' x * d' y) → ∃ e : (R' ⊗[R] dR R S) ≃ₐ[R'] dR R' S', (∀ (r' : R') (s : S), e (r' ⊗ₜ[R] algebraMap S (dR R S) s) = r' • algebraMap S' (dR R' S') (algebraMap S S' s)) ∧ (∀ (r' : R') (s : S), e (r' ⊗ₜ[R] ExteriorAlgebra.ι S (KaehlerDifferential.D R S s)) = r' • ExteriorAlgebra.ι S' (KaehlerDifferential.D R' S' (algebraMap S S' s))) ∧ (∀ (r' : R') (x : dR R S), d' (e (r' ⊗ₜ[R] x)) = e (r' ⊗ₜ[R] d x)) ∧ (∀ (n : ℕ) (x : dR R S), x ∈ deg R S n → e (1 ⊗ₜ[R] x) ∈ deg R' S' n) ∧ (∀ (n : ℕ) (y : dR R' S'), y ∈ deg R' S' n → ∃ z : R' ⊗[R] dR R S, e z = y ∧ z ∈ LinearMap.range (LinearMap.lTensor R' ((deg R S n).subtype.restrictScalars R))))) ∧ (∀ (M : Submonoid R), Algebra.IsPushout R (Localization M) S (Localization (Algebra.algebraMapSubmonoid S M))) ∧ (∀ (I : Ideal R), Algebra.IsPushout R (R ⧸ I) S (S ⧸ I.map (algebraMap R S))) := by sorry

end OMA.S_mo_403667
