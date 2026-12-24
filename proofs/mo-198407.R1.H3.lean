import OMAReductions.R_mo_198407_R1

/-! Agent: codex
Model: gpt-6.2-astra
-/

namespace OMA.P_mo_198407_R1_H3
open Matrix OMA.S_mo_198407

lemma select_rank {n : ℕ} (s : Finset (Fin n)) : (selectDiag s).rank = s.card := by
  classical
  rw [selectDiag, Matrix.rank_diagonal]
  simp

lemma select_compl {n : ℕ} (s : Finset (Fin n)) : (1 : Mat n) - selectDiag s = selectDiag sᶜ := by
  classical
  ext i j
  by_cases h : i = j
  · subst j
    by_cases hi : i ∈ s <;> simp [selectDiag, Matrix.diagonal_apply_eq, hi]
  · simp [selectDiag, Matrix.diagonal_apply_ne _ h, Matrix.one_apply, h]

lemma select_binary {n : ℕ} (s : Finset (Fin n)) : binary (selectDiag s) := by
  classical
  intro i j
  by_cases h : i = j
  · subst j
    by_cases hi : i ∈ s <;> simp [selectDiag, hi]
  · simp [selectDiag, Matrix.diagonal_apply_ne _ h]

lemma balanced_select {n : ℕ} (s : Finset (Fin n)) :
    balanced 1 (selectDiag s) ↔ 2 * s.card = n := by
  classical
  rw [balanced, select_compl, select_rank, select_rank, Finset.card_compl, Fintype.card_fin]
  have hs : s.card ≤ n := by simpa using Finset.card_le_univ s
  have hb : binary (selectDiag s) := select_binary s
  have hc : binary (selectDiag sᶜ) := select_binary sᶜ
  constructor
  · rintro ⟨_, _, he⟩
    omega
  · intro he
    exact ⟨hb, hc, by omega⟩

lemma balanced_is_select {n : ℕ} {Q : Mat n} (h : balanced 1 Q) :
    ∃ s : Finset (Fin n), Q = selectDiag s := by
  classical
  let s := Finset.univ.filter fun i => Q i i = 1
  refine ⟨s, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst j
    rcases h.1 i i with hh | hh <;> simp [selectDiag, s, hh]
  · have h1 : (1 : Mat n) i j = 0 := by simp [Matrix.one_apply, hij]
    rcases h.2.1 i j with hh | hh <;> change (1 : Mat n) i j - Q i j = _ at hh
    · have : Q i j = 0 := by rw [h1] at hh; linarith
      simp [selectDiag, Matrix.diagonal_apply_ne _ hij, this]
    · rcases h.1 i j with hq | hq
      · simp [selectDiag, Matrix.diagonal_apply_ne _ hij, hq]
      · rw [h1, hq] at hh
        norm_num at hh

lemma h2 : ∀ (n : ℕ) (Q : Mat n), balanced 1 Q ↔
      ∃ s : Finset (Fin n), Q = selectDiag s ∧ 2 * s.card = n := by
  intro n Q
  constructor
  · intro h
    obtain ⟨s, rfl⟩ := balanced_is_select h
    exact ⟨s, rfl, (balanced_select s).mp h⟩
  · rintro ⟨s, rfl, hs⟩
    exact (balanced_select s).mpr hs

lemma h3 : ∀ n : ℕ, Odd n → ¬ ∃ Q : Mat n, balanced 1 Q := by
  intro n hn ⟨Q, hQ⟩
  obtain ⟨s, _, hs⟩ := (h2 n Q).mp hQ
  obtain ⟨k, hk⟩ := hn
  omega

end OMA.P_mo_198407_R1_H3

theorem OMA.solution : OMA.R_mo_198407_R1.H3 :=
  OMA.P_mo_198407_R1_H3.h3
