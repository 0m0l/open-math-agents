import OMAReductions.R_mo_393261_R1

namespace OMA.R_mo_393261_R1_H2_R1

/-- Cubic degree case (`d = 3`). -/
def H1 : Prop :=
  (∀ (n : ℕ) (u : Fin n → ℂ),
    (∀ j, IsAlgebraic ℚ (Complex.exp (u j))) →
    LinearIndependent ℚ u → AlgebraicIndependent ℚ u) →
  ∀ (a b w : ℂ),
    IsAlgebraic ℚ a → IsAlgebraic ℚ b → a ≠ 0 → a ≠ 1 →
    Complex.exp w = a → (minpoly ℚ b).natDegree = 3 →
    AlgebraicIndependent ℚ (fun j : Fin 2 => Complex.exp (b ^ (j.val + 1) * w))

/-- Higher degree cases (`4 ≤ d`). -/
def H2 : Prop :=
  (∀ (n : ℕ) (u : Fin n → ℂ),
    (∀ j, IsAlgebraic ℚ (Complex.exp (u j))) →
    LinearIndependent ℚ u → AlgebraicIndependent ℚ u) →
  ∀ (a b w : ℂ) (d : ℕ),
    IsAlgebraic ℚ a → IsAlgebraic ℚ b → a ≠ 0 → a ≠ 1 →
    Complex.exp w = a → 4 ≤ d → (minpoly ℚ b).natDegree = d →
    AlgebraicIndependent ℚ (fun j : Fin (d - 1) => Complex.exp (b ^ (j.val + 1) * w))

theorem main : H1 → H2 → OMA.R_mo_393261_R1.H2 := by
  intro h1 h2 hlog a b w d ha hb ha0 ha1 hw hd hdeg
  by_cases h3 : d = 3
  · subst h3
    exact h1 hlog a b w ha hb ha0 ha1 hw hdeg
  · exact h2 hlog a b w d ha hb ha0 ha1 hw (by omega) hdeg

end OMA.R_mo_393261_R1_H2_R1
