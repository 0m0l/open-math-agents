import OMAReductions.R_mo_438294_R1

namespace OMA.R_mo_438294_R1_H1_R1

/-- Even case of `mo-438294.R1.H1`. -/
def H1 : Prop :=
  ∀ d : ℕ, Even d → 2 ≤ d → Squarefree d → d % 4 = 2 →
    AlgebraicIndependent ℚ
      ![(Real.pi : ℂ), Complex.exp ((Real.pi : ℂ) * Complex.I * (Real.sqrt d : ℂ))]

/-- Odd case of `mo-438294.R1.H1`. -/
def H2 : Prop :=
  ∀ d : ℕ, Odd d → 2 ≤ d → Squarefree d → d % 4 = 2 →
    AlgebraicIndependent ℚ
      ![(Real.pi : ℂ), Complex.exp ((Real.pi : ℂ) * Complex.I * (Real.sqrt d : ℂ))]

theorem main : H1 → H2 → OMA.R_mo_438294_R1.H1 := by
  intro h1 h2 d
  rcases Nat.even_or_odd d with he | ho
  · exact h1 d he
  · exact h2 d ho

end OMA.R_mo_438294_R1_H1_R1
