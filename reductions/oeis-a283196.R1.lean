import OMAStatements.S_oeis_a283196

/-!
Split the two independent Zhi-Wei Sun four-square conjectures in OEIS A283196 into H1 and H2.
-/

namespace OMA.R_oeis_a283196_R1

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧
    x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n

def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧
    x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a283196.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a283196_R1
