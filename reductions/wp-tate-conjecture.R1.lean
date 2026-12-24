import OMAStatements.S_wp_tate_conjecture

namespace OMA.R_wp_tate_conjecture_R1

open AlgebraicGeometry CategoryTheory OMA.S_wp_tate_conjecture

/-- Low-codimension Tate conjecture (`i ≤ 1`, including the divisor case `i = 1`). -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [Field.FG K] (X : Scheme.{0}) [IsIntegral X]
    (f : X ⟶ fieldSpec K) (N : ℕ),
    letI : GradedAlgebra (projectiveGrading K N) := MvPolynomial.gradedAlgebra
    ∀ (e : X ⟶ Proj (projectiveGrading K N)),
    Smooth f → IsClosedImmersion e → e ≫ projectiveBase K N = f →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : K) ≠ 0 → ∀ i : ℕ, i ≤ 1 → tateInDegree f ℓ i

/-- Higher-codimension Tate conjecture (`2 ≤ i`) over finitely generated fields of characteristic
zero. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [Field.FG K] [CharZero K] (X : Scheme.{0}) [IsIntegral X]
    (f : X ⟶ fieldSpec K) (N : ℕ),
    letI : GradedAlgebra (projectiveGrading K N) := MvPolynomial.gradedAlgebra
    ∀ (e : X ⟶ Proj (projectiveGrading K N)),
    Smooth f → IsClosedImmersion e → e ≫ projectiveBase K N = f →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : K) ≠ 0 → ∀ i : ℕ, 2 ≤ i → tateInDegree f ℓ i

/-- Higher-codimension Tate conjecture (`2 ≤ i`) over finitely generated fields of positive
characteristic (`ringChar K ≠ 0`). -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [Field.FG K] (X : Scheme.{0}) [IsIntegral X]
    (f : X ⟶ fieldSpec K) (N : ℕ),
    letI : GradedAlgebra (projectiveGrading K N) := MvPolynomial.gradedAlgebra
    ∀ (e : X ⟶ Proj (projectiveGrading K N)),
    ringChar K ≠ 0 →
    Smooth f → IsClosedImmersion e → e ≫ projectiveBase K N = f →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : K) ≠ 0 → ∀ i : ℕ, 2 ≤ i → tateInDegree f ℓ i

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wp_tate_conjecture.main := by
  intro hLow hZero hPos K _ _ X _ f N e hSm hImm he ℓ _ hℓ i
  by_cases hi : i ≤ 1
  · exact hLow K X f N e hSm hImm he ℓ hℓ i hi
  · have hi2 : 2 ≤ i := by omega
    by_cases hch : ringChar K = 0
    · have : CharP K 0 := hch ▸ ringChar.charP K
      have : CharZero K := CharP.charP_to_charZero K
      exact hZero K X f N e hSm hImm he ℓ hℓ i hi2
    · exact hPos K X f N e hch hSm hImm he ℓ hℓ i hi2

end OMA.R_wp_tate_conjecture_R1
