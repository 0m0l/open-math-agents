import OMAStatements.S_mo_282134

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_282134.main := by
  intro C _ ι A B degree hex
  constructor
  · refine ⟨1, rfl, ?_⟩
    intro i l hl
    obtain ⟨f, hf⟩ := hex i l hl
    exact ⟨f, by simp [Nat.factorization_eq_zero_of_not_dvd hf]⟩
  · intro B' hmul m hm q hq
    refine ⟨m, rfl, ?_⟩
    intro i l hl
    obtain ⟨f, hf⟩ := hex i l hl
    have hf0 : degree f ≠ 0 := fun h => hf (h ▸ dvd_zero l)
    have hm0 : m ≠ 0 := Nat.ne_of_gt hm
    have hval : (degree (f ≫ q i)).factorization l = m.factorization l := by
      rw [hmul, hq i, Nat.factorization_mul hf0 hm0]
      simp [Nat.factorization_eq_zero_of_not_dvd hf]
    refine ⟨f ≫ q i, hval, ?_⟩
    rw [hval]
    exact (hl.pow_dvd_iff_le_factorization hm0).2 le_rfl
