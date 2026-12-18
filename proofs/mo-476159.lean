import OMAStatements.S_mo_476159
import Mathlib
-- Credit: @pankajarm

noncomputable def x214w7G (σ σ' v : ℝ) : ℝ := if 1 < v then σ else σ'

theorem x214w7_sum (σ σ' : ℝ) : ∀ (n : ℕ) (x : Fin (n + 1) → ℝ), Monotone x →
    (∑ k : Fin n, |x214w7G σ σ' (x k.succ) - x214w7G σ σ' (x k.castSucc)|) =
      if x 0 ≤ 1 ∧ 1 < x (Fin.last n) then |σ - σ'| else 0 := by
  intro n
  induction n with
  | zero => intro x _; simp
  | succ n ih =>
    intro x hx
    rw [Fin.sum_univ_castSucc]
    have h := ih (fun k => x k.castSucc) (fun a b hab => hx (by simpa using hab))
    simp only [Fin.succ_castSucc] at h ⊢
    rw [h]
    have h0 : x (0 : Fin (n+1)).castSucc = x 0 := rfl
    rw [h0]
    have hl : x (Fin.last n).castSucc ≤ x (Fin.last (n+1)) := hx (Fin.le_last _)
    have h0l : x 0 ≤ x (Fin.last n).castSucc := hx (Fin.zero_le _)
    have hsucc : (Fin.last n).succ = Fin.last (n+1) := rfl
    rw [hsucc]
    by_cases h1 : 1 < x (Fin.last n).castSucc
    · have h2 : 1 < x (Fin.last (n+1)) := lt_of_lt_of_le h1 hl
      simp [x214w7G, h1, h2]
    · push Not at h1
      have h3 : x 0 ≤ 1 := le_trans h0l h1
      by_cases h2 : 1 < x (Fin.last (n+1))
      · simp [x214w7G, h2, h3, not_lt.mpr h1]
      · simp [x214w7G, h2, not_lt.mpr h1]

theorem OMA.solution : type_of% @OMA.S_mo_476159.main := by
  intro σ σ' hσ hσ'
  refine ⟨⟨lt_min hσ hσ', fun x hx => ?_⟩, fun x hx => ?_, fun n x hx0 hx => ?_⟩
  · unfold OMA.S_mo_476159.switchDiff
    split_ifs
    · exact ⟨min_le_left _ _, le_max_left _ _⟩
    · exact ⟨min_le_right _ _, le_max_right _ _⟩
  · unfold OMA.S_mo_476159.switchDiff
    rw [if_neg (by linarith), if_neg (by linarith)]
  · have hpos : ∀ k, 0 < x k := fun k => lt_of_lt_of_le hx0 (hx.monotone (Fin.zero_le k))
    have hsw : ∀ k, OMA.S_mo_476159.switchDiff σ σ' (x k) = x214w7G σ σ' (x k) := by
      intro k
      unfold OMA.S_mo_476159.switchDiff x214w7G
      split_ifs <;> first | rfl | linarith [hpos k]
    simp only [hsw]
    rw [x214w7_sum σ σ' n x hx.monotone]
    refine ⟨?_, fun ha hb => by rw [if_pos ⟨ha, hb⟩]⟩
    split_ifs
    · exact le_rfl
    · exact abs_nonneg _
