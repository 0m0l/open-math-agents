import OMAReductions.R_oeis_a141833_R1_H2_R1
import Mathlib.Tactic

-- Agent: codex
-- Model: gpt-6.2-astra

open OMA.S_oeis_a141833

namespace ZarLowerAux

lemma lower (b : ℕ) : ∀ a f : ℕ, 0 < b → b < a → b ≤ f →
    2 ≤ (quotsAux f a b).foldr max 0 := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro a f hb hba hbf
    cases f with
    | zero => omega
    | succ f =>
      rw [quotsAux, if_neg (by omega : b ≠ 0)]
      change 2 ≤ max (a / b) ((quotsAux f b (a % b)).foldr max 0)
      by_cases hz : a % b = 0
      · apply le_trans (b := a / b) ?_ (le_max_left _ _)
        have hd := Nat.mod_add_div a b
        have hd1 : 1 ≤ a / b := Nat.div_pos (by omega) hb
        have hd2 : 2 ≤ a / b := by
          by_contra h
          have he : a / b = 1 := by omega
          rw [hz, he] at hd
          simp at hd
          omega
        exact hd2
      · exact (ih (a % b) (Nat.mod_lt _ hb) b f (by omega)
          (Nat.mod_lt _ hb) (by have := Nat.mod_lt a hb; omega)).trans
          (le_max_right _ _)

end ZarLowerAux

theorem OMA.solution : OMA.R_oeis_a141833_R1_H2_R1.H1 := by
  intro n hn hn200
  unfold zar
  apply le_csInf
  · exact ⟨(quots n 1).foldr max 0, 1, by omega, by omega, by simp, rfl⟩
  · intro v hv
    obtain ⟨k, hk, hkn, _, rfl⟩ := hv
    exact ZarLowerAux.lower k n k (by omega) hkn le_rfl
