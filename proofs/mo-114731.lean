import OMAStatements.S_mo_114731
open OMA.S_mo_114731

-- The finite facts about Q are one decide. For the last part, with g = (a 1, 1) and h = (xa 0, 1)
-- the squares of g, h and g h all equal (z, 1), so f (z, 1) = f (z, 1) ^ 2, i.e. -1 = 1.

theorem OMA.solution : type_of% @OMA.S_mo_114731.main := by
  have hz : z ≠ 1 := by decide
  have hQ : ∀ a b : Q, (a * b * a⁻¹ * b⁻¹ = 1 ∨ a * b * a⁻¹ * b⁻¹ = z) ∧ (a = 1 ∨ a = z → a * b = b * a) := by
    decide
  refine ⟨inferInstance, fun n g => Prod.ext ((hQ _ _).2 n.2) (mul_comm _ _),
    fun g => ⟨g.1, Or.inl (mul_inv_cancel g.1)⟩, fun g h => (hQ g.1 h.1).1, fun g h => by simp,
    Finite.of_injective (fun g => g.1.1) fun a b h => Subtype.ext (Prod.ext h (a.2.trans b.2.symm)),
    if_pos rfl, fun n m => ?_, fun n => by simp [chi, apply_ite], fun ⟨f, hf⟩ => ?_⟩
  · rcases n.2 with h | h <;> rcases m.2 with k | k <;> simp [chi, h, k, hz, show z * z = 1 by decide]
  · have := congrArg (· ^ 2) (map_mul f (.a 1, 1) (.xa 0, 1))
    simp only [mul_pow, ← map_pow] at this
    change f (z, 1) = f (z, 1) * f (z, 1) at this
    norm_num [hf ⟨(z, 1), Or.inr rfl⟩, chi, hz] at this
