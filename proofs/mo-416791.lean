import OMAStatements.S_mo_416791
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_416791.main := by
  intro R A B Q C D _ _ _ _ _ _ _ _ _ _ _ _ _ i p δ j hi hip hpδ hδj hj he
  obtain ⟨e, he⟩ := he
  by_cases h : ∀ b, p b = 0
  · exact Or.inl ⟨hi, fun b => (hip b).1 (h b)⟩
  · push_neg at h
    obtain ⟨b, hb⟩ := h
    have hn : e (p b) ≠ 0 := fun hz => hb (he (hz.trans (map_zero e).symm))
    have hz : δ (p b) = 0 := (hpδ _).2 ⟨b, rfl⟩
    have hall (q : Q) : δ q = 0 := by
      have eq : e (p b) • q = e q • p b := he (by simp [mul_comm])
      have eq' := congrArg δ eq
      simp only [map_smul, hz, smul_zero] at eq'
      exact (smul_eq_zero.mp eq').resolve_left hn
    right
    refine ⟨?_, hj⟩
    intro x y hxy
    obtain ⟨q, hq⟩ := (hδj (x-y)).1 (by simp [hxy])
    exact sub_eq_zero.mp (hq.symm.trans (hall q))
