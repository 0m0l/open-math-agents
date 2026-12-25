import OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R2_H1_R1_H1_R1
import Mathlib

-- Credit: @pankajarm

theorem OMA.solution : OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R2_H1_R1_H1_R1.H3 := by
  classical
  intro α σ _ M hn hsync hexpand
  -- Some letter must identify two states, since injections compose.
  have hpair : ∃ (a : α) (x y : σ), x ≠ y ∧ M.step x a = M.step y a := by
    by_contra! h
    have hinj (w : List α) : Function.Injective (fun x => M.evalFrom x w) := by
      induction w with
      | nil => exact fun _ _ he => he
      | cons a w ih =>
        intro x y he
        by_contra hxy
        exact h a x y hxy (ih he)
    obtain ⟨w, p, hw⟩ := hsync
    obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.mp hn
    exact hxy (hinj w ((hw x).trans (hw y).symm))
  obtain ⟨a, x, y, hxy, he⟩ := hpair
  -- Each expansion prepends at most n letters and adds at least one state.
  have build (k : ℕ) (hk : k + 2 ≤ Fintype.card σ) :
      ∃ (w : List α) (S : Finset σ), w.length ≤ k * Fintype.card σ + 1 ∧
        k + 2 ≤ S.card ∧ ∀ q ∈ S, M.evalFrom q w = M.step x a := by
    induction k with
    | zero =>
      refine ⟨[a], {x, y}, by simp, by simp [hxy], ?_⟩
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · rfl
      · exact he.symm
    | succ k ih =>
      obtain ⟨w, S, hw, hS, hreset⟩ := ih (by omega)
      rw [Nat.succ_mul]
      by_cases hs : S.card < Fintype.card σ
      · obtain ⟨v, T, hv, hT, hvT⟩ := hexpand S (by omega) hs
        refine ⟨v ++ w, T, ?_, by omega, ?_⟩
        · rw [List.length_append]
          omega
        · intro q hq
          rw [M.evalFrom_of_append]
          exact hreset _ (hvT q hq)
      · exact ⟨w, S, by omega, by omega, hreset⟩
  obtain ⟨w, S, hw, hS, hreset⟩ := build (Fintype.card σ - 2) (by omega)
  have hall : S = Finset.univ := Finset.eq_of_subset_of_card_le
    (Finset.subset_univ S) (by rw [Finset.card_univ]; omega)
  refine ⟨w, ⟨M.step x a, fun q => hreset q (by simp [hall])⟩, hw.trans ?_⟩
  generalize Fintype.card σ = n at hn ⊢
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left, show 2 + k - 1 = 1 + k by omega]
  exact le_of_eq (by ring)
