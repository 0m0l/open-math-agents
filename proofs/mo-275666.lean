import OMAStatements.S_mo_275666

theorem OMA.solution : type_of% @OMA.S_mo_275666.main := by
  intro n h1 h2
  have t (a : ℕ) (h : a * (a + 1) / 2 ≤ n) : a < 21 := by
    by_contra; have : 21 * 22 ≤ a * (a + 1) := Nat.mul_le_mul (by omega) (by omega); omega
  have := (by decide +kernel : ∀ n < 201, 1 ≤ n → ((¬ ∃ a < 21, ∃ b < 21, ∃ c < 21, 0 < a ∧ 0 < b ∧ 0 < c ∧
    a * (a + 1) / 2 + b * (b + 1) / 2 + c * (c + 1) / 2 = n) ↔ n ∈ ({1, 2, 4, 6, 11, 20, 29} : Finset ℕ)))
    n (by omega) h1
  rw [← this]
  exact not_congr ⟨fun ⟨a, b, c, h⟩ => ⟨a, t a (by omega), b, t b (by omega), c, t c (by omega), h⟩,
    fun ⟨a, _, b, _, c, _, h⟩ => ⟨a, b, c, h⟩⟩
