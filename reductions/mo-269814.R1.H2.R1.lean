import OMAReductions.R_mo_269814_R1

namespace OMA.R_mo_269814_R1_H2_R1

/-- Residue class `n % 3 = 0` of `mo-269814.R1.H2`. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 3 = 0 → 200 < n → Even n → (∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x.totient + y.totient)

/-- Residue class `n % 3 = 1` of `mo-269814.R1.H2`. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 3 = 1 → 200 < n → Even n → (∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x.totient + y.totient)

/-- Residue class `n % 3 = 2` of `mo-269814.R1.H2`. -/
def H3 : Prop :=
  ∀ n : ℕ, n % 3 = 2 → 200 < n → Even n → (∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x.totient + y.totient)

theorem main : H1 → H2 → H3 → OMA.R_mo_269814_R1.H2 := by
  intro h1 h2 h3 n
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with hm | hm | hm
  · exact h1 n hm
  · exact h2 n hm
  · exact h3 n hm

end OMA.R_mo_269814_R1_H2_R1
