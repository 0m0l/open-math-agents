import OMAReductions.R_mo_385708_R1

namespace OMA.R_mo_385708_R1_H2_R1

open OMA.S_mo_385708

/-- Low ambient projective dimension: varieties embedded in `ℙ¹` or `ℙ²` (`n ≤ 2`). -/
def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 2 → ∀ (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)),
    IsSmoothProjectiveIdeal I → ∀ x₀ : projectiveZeroLocus I,
      let G := FundamentalGroup (projectiveZeroLocus I) x₀
      let S := inducedOuterAutSubgroup I x₀
      (¬ ∃ (K : Type) (k : Field K),
        letI := k
        NumberField K ∧
          ∃ e : Multiplicative (NumberField.RingOfIntegers K) ≃* G,
            S ≤ ((QuotientGroup.mk' (innerAut G)).comp
              ((MulAut.congr e).toMonoidHom.comp
                ((MulAutMultiplicative (NumberField.RingOfIntegers K)).symm.toMonoidHom.comp
                  AddAut.mulLeft))).range) → S.FG

/-- Higher ambient projective dimension: varieties embedded in `ℙⁿ` with `n ≥ 3`. -/
def H2 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)),
    IsSmoothProjectiveIdeal I → ∀ x₀ : projectiveZeroLocus I,
      let G := FundamentalGroup (projectiveZeroLocus I) x₀
      let S := inducedOuterAutSubgroup I x₀
      (¬ ∃ (K : Type) (k : Field K),
        letI := k
        NumberField K ∧
          ∃ e : Multiplicative (NumberField.RingOfIntegers K) ≃* G,
            S ≤ ((QuotientGroup.mk' (innerAut G)).comp
              ((MulAut.congr e).toMonoidHom.comp
                ((MulAutMultiplicative (NumberField.RingOfIntegers K)).symm.toMonoidHom.comp
                  AddAut.mulLeft))).range) → S.FG

theorem main : H1 → H2 → OMA.R_mo_385708_R1.H2 := by
  intro h1 h2 n I hI x₀ G S hnot
  by_cases hn : n ≤ 2
  · exact h1 n hn I hI x₀ hnot
  · exact h2 n (by omega) I hI x₀ hnot

end OMA.R_mo_385708_R1_H2_R1
