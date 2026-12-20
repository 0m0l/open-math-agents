import OMAStatements.S_zariski_cancellation_affine_three_space

-- Reduction zariski-cancellation-affine-three-space.R1 of Zariski cancellation for A^3 over C
-- Credit: @zxcipo753

/-!
# Locally nilpotent derivation trichotomy for Zariski cancellation of `𝔸³` over `ℂ`

Classifies any `ℂ`-algebra `A` with `A[T] ≃ₐ[ℂ] ℂ[x₁, x₂, x₃, x₄]` by the presence of locally
nilpotent `ℂ`-derivations (LNDs) and slices:

* `H1`: `A` admits a locally nilpotent derivation with a slice (`D s = 1`), splitting off a
  polynomial variable.
* `H2`: `A` admits a nonzero locally nilpotent derivation, but none with a slice.
* `H3`: `A` is rigid (every locally nilpotent `ℂ`-derivation vanishes identically), which is
  ruled out (`False`).
-/

namespace OMA.R_zariski_cancellation_affine_three_space_R1

/-- Case 1: `A` admits a locally nilpotent `ℂ`-derivation with a slice (`D s = 1`). -/
def H1 : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℂ A],
    Nonempty (Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ) →
    (∃ (D : Derivation ℂ A A) (s : A), (∀ a : A, ∃ m : ℕ, (⇑D)^[m] a = 0) ∧ D s = 1) →
      Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin 3) ℂ)

/-- Case 2: `A` admits a nonzero locally nilpotent `ℂ`-derivation, none with a slice. -/
def H2 : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℂ A],
    Nonempty (Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ) →
    (¬ ∃ (D : Derivation ℂ A A) (s : A), (∀ a : A, ∃ m : ℕ, (⇑D)^[m] a = 0) ∧ D s = 1) →
    (∃ (D : Derivation ℂ A A) (a₀ : A), (∀ a : A, ∃ m : ℕ, (⇑D)^[m] a = 0) ∧ D a₀ ≠ 0) →
      Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin 3) ℂ)

/-- Case 3: no LND-rigid `ℂ`-algebra satisfies `A[T] ≃ₐ[ℂ] ℂ[x₁, x₂, x₃, x₄]`. -/
def H3 : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℂ A],
    Nonempty (Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ) →
    (∀ D : Derivation ℂ A A, (∀ a : A, ∃ m : ℕ, (⇑D)^[m] a = 0) → ∀ a : A, D a = 0) →
      False

theorem main : H1 → H2 → H3 → type_of% @OMA.S_zariski_cancellation_affine_three_space.main := by
  intro h1 h2 h3 A _ _ hiso
  by_cases hslice : ∃ (D : Derivation ℂ A A) (s : A),
      (∀ a : A, ∃ m : ℕ, (⇑D)^[m] a = 0) ∧ D s = 1
  · exact h1 A hiso hslice
  · by_cases hlnd : ∃ (D : Derivation ℂ A A) (a₀ : A),
        (∀ a : A, ∃ m : ℕ, (⇑D)^[m] a = 0) ∧ D a₀ ≠ 0
    · exact h2 A hiso hslice hlnd
    · refine False.elim (h3 A hiso ?_)
      intro D hnil a
      by_contra hne
      exact hlnd ⟨D, a, hnil, hne⟩

end OMA.R_zariski_cancellation_affine_three_space_R1
