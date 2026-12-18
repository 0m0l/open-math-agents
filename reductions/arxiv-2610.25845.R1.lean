import OMAStatements.S_arxiv_2610_25845

/-!
# Conjunction split of `arxiv-2610.25845`

The target `main` is a conjunction of 2 separate claims. Each claim is one hypothesis below, and
`main` reassembles them with the anonymous constructor.
-/

namespace OMA.R_arxiv_2610_25845_R1

open OMA.S_arxiv_2610_25845

/-- The first conjunct of `main`. -/
def H1 : Prop :=
  (∀ (R A : Type) [CommRing R] [CommRing A] [Algebra R A] (J : Ideal A), J ≠ ⊥ →
      Nonempty (A ≃ₐ[R] A ⧸ J) →
      (∃ f : A →ₐ[R] A, Function.Surjective f ∧ ¬ Function.Injective f) ∧
        IsEmpty (A ≃ₗ[A] A ⧸ J))

/-- The second conjunct of `main`. -/
def H2 : Prop :=
  (∀ (R : Type) [CommRing R],
      Nonempty (MvPolynomial ℕ R ≃ₐ[R]
        MvPolynomial ℕ R ⧸ Ideal.span {(MvPolynomial.X 0 : MvPolynomial ℕ R)}))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2610_25845.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_arxiv_2610_25845_R1
