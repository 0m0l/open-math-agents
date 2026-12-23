import OMAReductions.R_mo_515117_R2

-- Credit: @bigdegenenergy.

open scoped BigOperators

private theorem quadMembers {Q : ℕ → Prop}
    (hQ : ∀ m, Q m ↔ ∃ p, 11 ≤ p ∧ p.Prime ∧ (p + 2).Prime ∧ (p + 6).Prime ∧
      (p + 8).Prime ∧ (m = p ∨ m = p + 2 ∨ m = p + 6 ∨ m = p + 8))
    (p : ℕ) (hp : 11 ≤ p ∧ p.Prime ∧ (p + 2).Prime ∧ (p + 6).Prime ∧ (p + 8).Prime) :
    Q p ∧ Q (p + 2) ∧ Q (p + 6) ∧ Q (p + 8) := by
  rcases hp with ⟨h, h₀, h₂, h₆, h₈⟩
  exact ⟨(hQ _).2 ⟨p, h, h₀, h₂, h₆, h₈, Or.inl rfl⟩,
    (hQ _).2 ⟨p, h, h₀, h₂, h₆, h₈, Or.inr (Or.inl rfl)⟩,
    (hQ _).2 ⟨p, h, h₀, h₂, h₆, h₈, Or.inr (Or.inr (Or.inl rfl))⟩,
    (hQ _).2 ⟨p, h, h₀, h₂, h₆, h₈, Or.inr (Or.inr (Or.inr rfl))⟩⟩

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_mo_515117_R2.H1 := by
  intro Q hQ A hA
  obtain ⟨q11, q13, q17, q19⟩ : Q 11 ∧ Q 13 ∧ Q 17 ∧ Q 19 := quadMembers hQ 11 (by norm_num)
  obtain ⟨q101, q103, _, _⟩ : Q 101 ∧ Q 103 ∧ Q 107 ∧ Q 109 := quadMembers hQ 101 (by norm_num)
  obtain ⟨q191, _, q197, _⟩ : Q 191 ∧ Q 193 ∧ Q 197 ∧ Q 199 := quadMembers hQ 191 (by norm_num)
  obtain ⟨q821, q823, q827, q829⟩ : Q 821 ∧ Q 823 ∧ Q 827 ∧ Q 829 :=
    quadMembers hQ 821 (by norm_num)
  obtain ⟨q1481, q1483, q1487, q1489⟩ : Q 1481 ∧ Q 1483 ∧ Q 1487 ∧ Q 1489 :=
    quadMembers hQ 1481 (by norm_num)
  obtain ⟨q2081, q2083, q2087, q2089⟩ : Q 2081 ∧ Q 2083 ∧ Q 2087 ∧ Q 2089 :=
    quadMembers hQ 2081 (by norm_num)
  obtain ⟨q5651, _, _, _⟩ : Q 5651 ∧ Q 5653 ∧ Q 5657 ∧ Q 5659 :=
    quadMembers hQ 5651 (by norm_num)
  obtain ⟨q13001, q13003, q13007, q13009⟩ : Q 13001 ∧ Q 13003 ∧ Q 13007 ∧ Q 13009 :=
    quadMembers hQ 13001 (by norm_num)
  obtain ⟨q21011, q21013, q21017, q21019⟩ : Q 21011 ∧ Q 21013 ∧ Q 21017 ∧ Q 21019 :=
    quadMembers hQ 21011 (by norm_num)
  obtain ⟨_, _, _, q31729⟩ : Q 31721 ∧ Q 31723 ∧ Q 31727 ∧ Q 31729 :=
    quadMembers hQ 31721 (by norm_num)
  obtain ⟨_, _, _, q34849⟩ : Q 34841 ∧ Q 34843 ∧ Q 34847 ∧ Q 34849 :=
    quadMembers hQ 34841 (by norm_num)
  obtain ⟨q51341, q51343, q51347, q51349⟩ : Q 51341 ∧ Q 51343 ∧ Q 51347 ∧ Q 51349 :=
    quadMembers hQ 51341 (by norm_num)
  clear hQ
  constructor
  · intro n hlo hhi hadm
    have hcases : n = 1582 ∨ n = 1584 ∨ n = 1588 ∨ n = 1590 ∨
        n = 1642 ∨ n = 1644 ∨ n = 1648 ∨ n = 1650 ∨
        n = 1672 ∨ n = 1674 ∨ n = 1678 ∨ n = 1680 ∨
        n = 1702 ∨ n = 1704 ∨ n = 1708 ∨ n = 1710 ∨
        n = 1762 ∨ n = 1764 ∨ n = 1768 ∨ n = 1770 := by
      rw [hA] at hadm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hadm
      interval_cases n <;> norm_num at hadm <;> norm_num
    clear hA hadm hlo hhi
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨{101, 1481}, by decide, by simp [Finset.forall_mem_insert, *], by decide⟩
    · exact ⟨{101, 1483}, by decide, by simp [Finset.forall_mem_insert, *], by decide⟩
    · exact ⟨{101, 1487}, by decide, by simp [Finset.forall_mem_insert, *], by decide⟩
    · exact ⟨{101, 1489}, by decide, by simp [Finset.forall_mem_insert, *], by decide⟩
    · exact ⟨{11, 13, 17, 19, 101, 1481}, by decide, by simp [Finset.forall_mem_insert, *], by decide⟩
    · exact ⟨{821, 823}, by decide, by simp [Finset.forall_mem_insert, *], by decide⟩
    · exact ⟨{821, 827}, by decide, by simp [Finset.forall_mem_insert, *], by decide⟩
    · exact ⟨{821, 829}, by decide, by simp [Finset.forall_mem_insert, *], by decide⟩
    · exact ⟨{191, 1481}, by decide, by simp [Finset.forall_mem_insert, *], by decide⟩
    · exact ⟨{191, 1483}, by decide, by simp [Finset.forall_mem_insert, *], by decide⟩
    · exact ⟨{191, 1487}, by decide, by simp [Finset.forall_mem_insert, *], by decide⟩
    · exact ⟨{191, 1489}, by decide, by simp [Finset.forall_mem_insert, *], by decide⟩
    · exact ⟨{11, 13, 191, 1487}, by decide, by simp [Finset.forall_mem_insert, *], by decide⟩
    · exact ⟨{11, 13, 191, 1489}, by decide, by simp [Finset.forall_mem_insert, *], by decide⟩
    · exact ⟨{11, 13, 197, 1487}, by decide, by simp [Finset.forall_mem_insert, *], by decide⟩
    · exact ⟨{11, 13, 197, 1489}, by decide, by simp [Finset.forall_mem_insert, *], by decide⟩
    · exact ⟨{11, 101, 821, 829}, by decide, by simp [Finset.forall_mem_insert, *], by decide⟩
    · exact ⟨{11, 101, 823, 829}, by decide, by simp [Finset.forall_mem_insert, *], by decide⟩
    · exact ⟨{11, 101, 827, 829}, by decide, by simp [Finset.forall_mem_insert, *], by decide⟩
    · exact ⟨{11, 103, 827, 829}, by decide, by simp [Finset.forall_mem_insert, *], by decide⟩
  · intro n hlo hhi hadm
    have hcases : n = 53422 ∨ n = 53424 ∨ n = 53428 ∨ n = 53430 ∨
        n = 53452 ∨ n = 53454 ∨ n = 53458 ∨ n = 53460 ∨
        n = 53512 ∨ n = 53514 ∨ n = 53518 ∨ n = 53520 ∨
        n = 53542 ∨ n = 53544 ∨ n = 53548 ∨ n = 53550 ∨
        n = 53572 ∨ n = 53574 ∨ n = 53578 ∨ n = 53580 := by
      rw [hA] at hadm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hadm
      interval_cases n <;> norm_num at hadm <;> norm_num
    clear hA hadm hlo hhi
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨{2081, 51341}, by decide, by simp [Finset.forall_mem_insert, *], by decide⟩
    · exact ⟨{2081, 51343}, by decide, by simp [Finset.forall_mem_insert, *], by decide⟩
    · exact ⟨{2081, 51347}, by decide, by simp [Finset.forall_mem_insert, *], by decide⟩
    · exact ⟨{2081, 51349}, by decide, by simp [Finset.forall_mem_insert, *], by decide⟩
    · exact ⟨{11, 13, 2081, 51347}, by decide, by simp [Finset.forall_mem_insert, *], by decide⟩
    · exact ⟨{11, 13, 2081, 51349}, by decide, by simp [Finset.forall_mem_insert, *], by decide⟩
    · exact ⟨{11, 13, 2087, 51347}, by decide, by simp [Finset.forall_mem_insert, *], by decide⟩
    · exact ⟨{11, 13, 2087, 51349}, by decide, by simp [Finset.forall_mem_insert, *], by decide⟩
    · exact ⟨{11, 5651, 13001, 34849}, by decide, by simp [Finset.forall_mem_insert, *], by decide⟩
    · exact ⟨{11, 5651, 13003, 34849}, by decide, by simp [Finset.forall_mem_insert, *], by decide⟩
    · exact ⟨{11, 5651, 13007, 34849}, by decide, by simp [Finset.forall_mem_insert, *], by decide⟩
    · exact ⟨{11, 5651, 13009, 34849}, by decide, by simp [Finset.forall_mem_insert, *], by decide⟩
    · exact ⟨{11, 101, 2081, 51349}, by decide, by simp [Finset.forall_mem_insert, *], by decide⟩
    · exact ⟨{11, 101, 2083, 51349}, by decide, by simp [Finset.forall_mem_insert, *], by decide⟩
    · exact ⟨{11, 101, 2087, 51349}, by decide, by simp [Finset.forall_mem_insert, *], by decide⟩
    · exact ⟨{11, 101, 2089, 51349}, by decide, by simp [Finset.forall_mem_insert, *], by decide⟩
    · exact ⟨{11, 821, 21011, 31729}, by decide, by simp [Finset.forall_mem_insert, *], by decide⟩
    · exact ⟨{11, 821, 21013, 31729}, by decide, by simp [Finset.forall_mem_insert, *], by decide⟩
    · exact ⟨{11, 821, 21017, 31729}, by decide, by simp [Finset.forall_mem_insert, *], by decide⟩
    · exact ⟨{11, 821, 21019, 31729}, by decide, by simp [Finset.forall_mem_insert, *], by decide⟩
