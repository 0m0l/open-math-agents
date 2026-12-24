import OMAReductions.R_mo_515272_R1

namespace OMA.R_mo_515272_R1_H2_R1

open OMA.S_mo_515272 (SatisfiesRecurrence RealZeroLimits SemialgebraicOver)

/-- Nonpositive lag coefficient branch. -/
def H1 : Prop :=
  ∀ (K : Subfield ℝ), (∀ x : K, IsAlgebraic ℚ (x : ℝ)) →
    ∀ (m : ℕ), 0 < m → ∀ (P : ℕ → Polynomial K) (a : Fin m → Polynomial K),
    SatisfiesRecurrence P a →
    (∃ (i : Fin m) (x : ℝ), (a i).eval₂ K.subtype x ≤ 0) →
    SemialgebraicOver K (RealZeroLimits K P)

/-- Strictly positive lag coefficients with some negative initial value. -/
def H2 : Prop :=
  ∀ (K : Subfield ℝ), (∀ x : K, IsAlgebraic ℚ (x : ℝ)) →
    ∀ (m : ℕ), 0 < m → ∀ (P : ℕ → Polynomial K) (a : Fin m → Polynomial K),
    SatisfiesRecurrence P a →
    (∀ (i : Fin m) (x : ℝ), 0 < (a i).eval₂ K.subtype x) →
    (∃ (i : Fin m) (x : ℝ), (P i.val).eval₂ K.subtype x < 0) →
    SemialgebraicOver K (RealZeroLimits K P)

theorem main : H1 → H2 → OMA.R_mo_515272_R1.H2 := by
  intro h1 h2 K hK m hm P a hrec hdisj
  by_cases hpos : ∀ (i : Fin m) (x : ℝ), 0 < (a i).eval₂ K.subtype x
  · have hneg : ∃ (i : Fin m) (x : ℝ), (P i.val).eval₂ K.subtype x < 0 := by
      rcases hdisj with ⟨i, x, hx⟩ | hneg
      · exact absurd hx (not_le_of_gt (hpos i x))
      · exact hneg
    exact h2 K hK m hm P a hrec hpos hneg
  · push Not at hpos
    exact h1 K hK m hm P a hrec hpos

end OMA.R_mo_515272_R1_H2_R1
