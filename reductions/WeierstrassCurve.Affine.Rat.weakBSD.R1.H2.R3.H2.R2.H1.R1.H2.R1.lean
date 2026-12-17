import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R2_H1_R1

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R2_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (x : E.tateShafarevich),
    (E.j = 0 ∨ E.j = 1728) →
    (2 : ℕ) • x = 0 → (∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x) → x = 0

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (x : E.tateShafarevich),
    E.j ≠ 0 → E.j ≠ 1728 →
    (2 : ℕ) • x = 0 → (∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x) → x = 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R2_H1_R1.H2 := by
  intro h1 h2 E _ x hx hdiv
  by_cases hj0 : E.j = 0
  · exact h1 E x (Or.inl hj0) hx hdiv
  · by_cases hj1728 : E.j = 1728
    · exact h1 E x (Or.inr hj1728) hx hdiv
    · exact h2 E x hj0 hj1728 hx hdiv

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R2_H1_R1_H2_R1
